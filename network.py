"""Train small bounded dot-product readers on final payloads, without hit labels."""
import os
for k in ['OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS']:
    os.environ[k]='1'
import torch
from torch import nn
from torch.nn.functional import normalize,one_hot,cross_entropy
from math import pi,log
from time import perf_counter
import json
import sys
from functools import lru_cache

torch.set_num_threads(1)
H=4
R=24
D=8

@lru_cache(None)
def position(n):
    x=torch.arange(1,n+1)/n
    return torch.stack([2*x-1,x*x]+[f(2*pi*r*x) for r in [1,2,4]
                       for f in (torch.cos,torch.sin)],1)


def episode(b,n,c):
    query=normalize(torch.randn(b,16),dim=-1)
    k=normalize(torch.randn(b,n,16),dim=-1)
    loc=torch.rand(b,n).topk(c,dim=-1).indices
    ix=torch.arange(b)
    k[ix[:,None],loc]=query[:,None]
    p=torch.randint(0,4,(b,n))
    y=p[ix,loc.max(1).values]
    return query,k,p,y


class Reader(nn.Module):
    def __init__(self):
        super().__init__()
        self.pos=nn.Linear(8,8*2*H)
        self.ask=nn.Linear(16,H*R)
        self.map=nn.Linear(16,H*D)
        self.ask2=nn.Linear(H*D,H*R)
        self.head=nn.Sequential(nn.Linear(2*H*D,64),nn.GELU(),nn.Linear(64,4))
        nn.init.zeros_(self.ask.weight)
        nn.init.zeros_(self.ask2.weight)
        self.pos.weight.data.mul_(.3)
        self.pos.bias.data.zero_()

    def project(self,q,k,v):
        b,n,_=k.shape
        t=position(n)
        p=self.pos(t).reshape(n,2*H,8).transpose(0,1)
        K=normalize(torch.cat([k[:,None].expand(-1,2*H,-1,-1),
                               p[None].expand(b,-1,-1,-1)],-1),dim=-1)
        V=torch.cat([one_hot(v,4).float(),t[None,:,:4].expand(b,-1,-1)],-1)
        q0=nn.functional.pad(q,(0,8))[:,None]
        return K,V,q0,self.ask(q).reshape(b,H,R),self.map(q)

    def attend(self,z,adaptive=True,noise=None):
        K,V,q0,f,g=z
        b,_,n,_=K.shape
        def read(query,keys):
            logits=(normalize(q0+query,dim=-1)[:,:,None,:]@keys.transpose(-1,-2)).squeeze(2)
            p=(logits*(log(256*n)/2)).softmax(-1)
            return p@V
        def ask(g):
            return self.ask2(torch.tanh(g)).reshape(b,H,R)
        if adaptive:
            x=read(f,K[:,:H])
            if noise is not None:
                x=x+noise[:,:H]
            y=read(ask(g+x.flatten(1)),K[:,H:])
            if noise is not None:
                y=y+noise[:,H:]
            res=torch.cat([x,y],1)
        else:
            res=read(torch.cat([f,ask(g)],1),K)
            if noise is not None:
                res=res+noise
        return self.head(res.flatten(1))


def noise(b):
    return torch.rand(b,2*H,D)/16-1/32


def train(seed,counts):
    torch.manual_seed(seed)
    one=Reader()
    two=Reader()
    two.load_state_dict(one.state_dict())
    opts=[torch.optim.AdamW(net.parameters(),lr=.004,weight_decay=.001) for net in (one,two)]
    spent=[0.,0.]
    for i in range(1200):
        q,k,p,y=episode(32,64,counts[i%3])
        r=noise(32)
        for j,net in enumerate([one,two]):
            start=perf_counter()
            opt=opts[j]
            opt.zero_grad()
            out=net.attend(net.project(q,k,p),bool(j),r)
            loss=cross_entropy(out,y)
            loss.backward()
            opt.step()
            spent[j]+=perf_counter()-start
    print(json.dumps(dict(seed=seed,parameters=sum(x.numel() for x in one.parameters()),train_s=spent)),flush=True)
    return one.eval(),two.eval()


@torch.no_grad()
def test(seed,one,two):
    for n in [64,256,1024]:
        for c in [1,8,24]:
            score=torch.zeros(5,dtype=torch.long)
            for _ in range(16):
                q,k,v,y=episode(32,n,c)
                r=noise(32)
                a=one.project(q,k,v)
                b=two.project(q,k,v)
                preds=[one.attend(a,False,r),two.attend(b,True,r),two.attend(b,False,r),
                       one.attend(a,False),two.attend(b,True)]
                score+=(torch.stack(preds).argmax(-1)==y).sum(1)
            print(json.dumps(dict(seed=seed,n=n,hits=c,N=512,counts=score.tolist())),flush=True)
    times={}
    q,k,v,y=episode(16,1024,8)
    a=one.project(q,k,v)
    b=two.project(q,k,v)
    fun=[lambda:one.project(q,k,v),lambda:two.project(q,k,v),
         lambda:one.attend(a,False),lambda:two.attend(b,True),
         lambda:one.attend(one.project(q,k,v),False),lambda:two.attend(two.project(q,k,v),True)]
    for i in range(35):
        for j in torch.randperm(len(fun)).tolist():
            start=perf_counter()
            fun[j]()
            if i>=4:
                times.setdefault(j,[]).append((perf_counter()-start)*1e6)
    print(json.dumps(dict(seed=seed,us=[round(sorted(times[j])[15],1) for j in range(6)])),flush=True)


if __name__=='__main__':
    for seed in [17,23,47]:
        test(seed,*train(seed,[1,24,8] if '--dense' in sys.argv else [1,4,8]))
