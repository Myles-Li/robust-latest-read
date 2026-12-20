"""CPU experiment. Generated keys are fresh in every episode.
The encoder learns a matching metric. The readers are explicit programs."""
import os
for key in ['OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS']:
    os.environ[key]='1'
import numpy as np
import torch
from torch import nn
from time import perf_counter
import json
from check import cyclic

torch.set_num_threads(1)


def sample(B,n,c):
    latent=torch.randn(B,1,32)
    q=torch.cat([latent+torch.randn_like(latent)*.45,torch.randn(B,1,16)],2)
    x=torch.randn(B,n,32)
    r=torch.rand(B,n).argsort(1)
    if c<0:
        # Prefix of variable length, including an unrelated suffix.
        m=torch.arange(n)<torch.randint(1,n+1,(B,1))
    else:
        m=r<c
    a=torch.where(m[:,:,None],latent,x)+.45*torch.randn_like(x)
    return q,torch.cat([a,torch.randn(B,n,16)],2),m


class Metric(nn.Module):
    def __init__(self):
        super().__init__()
        self.enc=nn.Linear(48,32,bias=False)
        self.t=nn.Parameter(torch.tensor(.45))
    def forward(self,q,x):
        u=nn.functional.normalize(self.enc(q),dim=2)
        v=nn.functional.normalize(self.enc(x),dim=2)
        return 26*((u*v).sum(2)-self.t)


def train():
    m=Metric()
    opt=torch.optim.Adam(m.parameters(),lr=.008)
    for i in range(320):
        q,x,y=sample(24,64,4)
        loss=nn.functional.binary_cross_entropy_with_logits(m(q,x),y.float())
        opt.zero_grad()
        loss.backward()
        opt.step()
    return m.eval()


def last(mask):
    n=mask.shape[1]
    return np.where(mask.any(1),n-1-mask[:,::-1].argmax(1),-1)


def hazard(logit,keep=None):
    # Eq. 7 on selected candidates, then choose the maximal individual weight.
    miss=-np.logaddexp(0,logit)
    take=-np.logaddexp(0,-logit)
    if keep is not None:
        miss=np.where(keep,miss,0.)
        take=np.where(keep,take,-np.inf)
    return (take+miss[:,::-1].cumsum(1)[:,::-1]-miss).argmax(1)


def sparse(z):
    # Sparsemax, the alpha=2 support rule, with exact tie handling.
    s=np.sort(z,axis=1)[:,::-1]
    k=np.arange(1,s.shape[1]+1)
    t=(s.cumsum(1)-1)/k
    lens=(s>t).sum(1)
    return z>t[np.arange(len(z)),lens-1,None]


def other(z):
    n=z.shape[1]
    out={'latest':last(z>0),'first':np.where((z>0).any(1),(z>0).argmax(1),-1),
         'top':z.argmax(1),'stick':hazard(z),'sieve2':hazard(z,sparse(z))}
    for v in [2,4]:
        out['last'+str(v)]=last(z>v)
        out['stick'+str(v)]=hazard(z-v)
    out['sieveWide']=hazard(z,sparse(z/8))
    for a in [.002,.02,.2]:
        out['linear'+str(a)]=(z+np.arange(n)*a).argmax(1)
    return out


def tags(n):
    i=np.arange(n)
    return np.column_stack([np.ones(n),2*((i[:,None]>>np.arange((n-1).bit_length()))&1)-1])


def route(mask,pay,noise,adaptive,order=None,soft=False):
    N,n=mask.shape
    H=int(np.sqrt(n)/2)
    assert n==4*H**2
    i=np.arange(n)
    tag=tags(n)
    s=tag.shape[1]
    unit=np.eye(4)[pay]
    def boost(v,w):
        return np.expm1(np.log(w)*v) if soft else v*(w-1.)
    if adaptive:
        M=mask.reshape(N,H,4*H)
        add=boost(M,256*n).sum(2)
        seen=(n+add)/(9*n+add)+noise[:,:H,0]>.375
        g=last(seen)
        j=np.maximum(g,0)[:,None]*(4*H)+np.arange(4*H)
        j=j.reshape(N,H,4)
        w=256*n*2.5**np.arange(-3,1,dtype=float)
        noise=noise[:,H:]
    else:
        if order is not None:
            i=order
        j=np.broadcast_to(i.reshape(1,2*H,-1),(N,2*H,n//(2*H)))
        w=np.maximum(1.,256*n*1.3**np.arange(1-j.shape[2],1,dtype=float))
    b=np.arange(N)[:,None,None]
    add=boost(mask[b,j],w)
    den=9*n+add.sum(2,keepdims=True)
    # Affine baseline term includes all off-target keys.
    z=(tag.sum(0)+np.einsum('bhk,bhkd->bhd',add,tag[j]))/den+noise[:,:,:s]
    p=(unit.sum(1)[:,None,:]+np.einsum('bhk,bhkd->bhd',add,unit[b,j]))/den+noise[:,:,s:]
    loc=((z[:,:,1:]>0)*(1<<np.arange(s-1))).sum(2)
    loc=np.where(z[:,:,0]>.375,loc,-1)
    if adaptive:
        loc[g<0]=-1
    row=np.arange(N)
    key=loc.max(1)
    direct=np.where(key<0,-1,p[row,loc.argmax(1)].argmax(1))
    return key,direct


def wide(mask,noise):
    B,n=mask.shape
    h=int(np.sqrt(n))
    i=np.arange(h)
    w=256*n*(29/25)**(i-h+1)
    x=mask.reshape(B,h,h)*(w-1.)
    y=-1+2*(1+x)/(9*n+x.sum(2,keepdims=True))
    lo=np.min(w/(9*n+w.cumsum()))
    return last((y+noise>-1+lo+1/(9*n)).reshape(B,n))


def evaluate(seed,n,c,z,truth,rng):
    N=len(z)
    H=int(np.sqrt(n)/2)
    m=z>0
    y=last(truth)
    idx=np.arange(N)
    pay=rng.integers(4,size=(N,n))
    s=tags(n).shape[1]+4
    noise=rng.uniform(-1/32,1/32,(N,2*H,s))
    out=other(z)
    out['table']=np.where(m,np.arange(n),-1).max(1)
    out['wide']=wide(m,rng.uniform(-1/32,1/32,(N,2*H,2*H)))
    direct={}
    for name,ad,order,soft in [('two',True,None,False),('twoSoft',True,None,True),
            ('parallel',False,None,False),('parallelSoft',False,None,True),
            ('replay',False,None,False),('hash',False,rng.permutation(n),False)]:
        a=noise.copy()
        if name=='replay':
            # Two consecutive fixed batches, replies concatenated. Vectorized.
            a=noise
        out[name],direct[name]=route(1/(1+np.exp(-z)) if soft else m,pay,a,ad,order,soft)
    if n==1024:
        out['cyclic']=cyclic(m,noise[:,:,:11])
    assert np.array_equal(out['parallel'],out['replay'])
    assert np.array_equal(out['two'],out['latest'])
    assert np.array_equal(out['wide'],out['latest'])
    if n==1024:
        assert np.array_equal(out['cyclic'],out['latest'])
    a=out['latest']
    res={'seed':seed,'n':n,'count':c,'N':N,'true_hits':int(truth.sum()),
         'FP':int((m&~truth).sum()),'FN':int((~m&truth).sum()),
         'miss':int((a<0).sum()),'earlier':int(((a>=0)&(a<y)).sum()),
         'later':int((a>y).sum()),'position':{},'value_with_lookup':{},'value_direct':{}}
    for name,q in out.items():
        res['position'][name]=int((q==y).sum())
        res['value_with_lookup'][name]=int(((q>=0)&(pay[idx,q]==pay[idx,y])).sum())
    for name,p in direct.items():
        res['value_direct'][name]=int((p==pay[idx,y]).sum())
    print(json.dumps(res),flush=True)


def bench(m):
    n=1024
    N=16
    rng=np.random.default_rng(389)
    q,x,y=sample(N,n,8)
    z=m(q,x).numpy().astype(float)
    P=rng.integers(4,size=(N,n))
    a=np.zeros((N,32,15))
    mask=z>0
    index=np.where(mask,np.arange(n),-1).max(1)
    tasks={'metric':lambda:m(q,x),'softTwo':lambda:route(1/(1+np.exp(-z)),P,a,True,soft=True),
           'threshold':lambda:z>0,
           'two':lambda:route(mask,P,a,True),'parallel':lambda:route(mask,P,a,False),
           'cyclic':lambda:cyclic(mask,a[:,:,:11]),
           'wide':lambda:wide(mask,np.zeros((N,32,32))),
           'precomputed_lookup':lambda:P[np.arange(N),index],
           'last':lambda:last(mask),'lastAndValue':lambda:P[np.arange(N),last(mask).clip(0)],
           'stick':lambda:hazard(z),'sieve2':lambda:hazard(z,sparse(z))}
    for f in tasks.values():
        for _ in range(5): f()
    samples={k:[] for k in tasks}
    for _ in range(51):
        for k in rng.permutation(list(tasks)):
            start=perf_counter()
            tasks[k]()
            samples[k].append((perf_counter()-start)*1e6)
    print(json.dumps({'batch16_us_p10_median_p90':{k:np.percentile(v,[10,50,90]).round(2).tolist()
                                               for k,v in samples.items()}}))


if __name__=='__main__':
    for seed in [17,23,47]:
        torch.manual_seed(seed)
        start=perf_counter()
        model=train()
        print(json.dumps(dict(seed=seed,train_s=round(perf_counter()-start,4),
                              params=sum(p.numel() for p in model.parameters()),threshold=model.t.item())))
        rng=np.random.default_rng(seed)
        with torch.no_grad():
            for n in [64,256,1024]:
                for c in [1,8,-1]:
                    q,x,y=sample(192,n,c)
                    evaluate(seed,n,c,model(q,x).numpy().astype(float),y.numpy(),rng)
            bench(model)
