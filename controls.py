"""Reproduce the dense-prefix counterexample and differentiate two noise models."""
import os
for k in ['OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS']:
    os.environ[k]='1'
import numpy as np
from check import cyclic


def reproduce():
    n=1024
    x=np.arange(n)
    sizes=np.arange(32)
    v=np.column_stack([np.ones(n),2*((x[:,None]>>np.arange(10))&1)-1])
    ratios=[1,1.03,1.06,1.09,1.12,1.15,1.18,1.2,1.25,1.3,1.35,1.4,1.45,
            1.5,1.55,1.6,1.7,1.8,2,2.2,2.5,3,4]
    for name,m in [('dense',x<=x[:,None]),('sparse',np.isin(x[:,None]-x,[0,1,32]))]:
        noise=-v[:,None,:]/32
        assert np.array_equal(cyclic(m,noise),x)
        for label,slot in [('chunk',x.reshape(32,32)),('stripe',x.reshape(32,32).T)]:
            best=[]
            for r in ratios:
                boost=np.maximum(0,256*n*r**(sizes.astype(float)-31)-1)*m[:,slot]
                mean=((boost@np.ones(32))[:,:,None])
                out=(np.einsum('qhk,hkd->qhd',boost,v[slot])+v.sum(0))/(9*n+mean)
                obs=out+noise
                y=np.where(obs[:,:,0]>.375,(obs[:,:,1:]>0)@(2**np.arange(10)),-1).max(1)
                best.append((int((y==x).sum()),r))
            print(name,label,max(best),'of',n,'cyclic',n)
            assert max(best)[0]==(352 if name=='dense' else 1024)


def rounding():
    for n in [64,1024,65536]:
        for typ in [np.float16,np.float32]:
            # Latest single hit, direct and shifted formulas for a detection head.
            w=np.ones(n+1,dtype=np.float64)
            w[-1]=n
            w[0]=8*n
            v=np.r_[np.ones(n),-1.]
            def read(u):
                p=np.exp(u.astype(typ)).astype(np.float32)
                return float(p@v/p.sum())
            with np.errstate(all='ignore'):
                z=np.log(w)
                print(n,typ.__name__,round(read(z),6),round(read(z-z.max()),6),
                      round(float(w@v/w.sum()),6))


if __name__=='__main__':
    reproduce()
    rounding()
