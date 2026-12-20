"""Separate direct evaluation of normalized sums and interval endpoints.
Does not use the batched reader or its affine shortcut."""
import os
for k in ['OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS']:
    os.environ[k]='1'
import numpy as np


def interval():
    # Saturate positive and negative mass bounds independently. No
    # assumption on correlations between coordinates or on query noise.
    n=1024
    W=1+(n+1)*250*(32/25)**(np.arange(32)-31.)
    for h in [0,13,31]:
        rows=np.zeros((n+1,11))
        for j in range(32):
            rows[32*h+j,j%8]=(-1)**(j//8)
            for b in range(3):
                rows[32*h+j,8+b]=float(j>=8*(b+1))
        outside=np.setdiff1d(np.arange(n),np.arange(32*h,32*(h+1)))
        rows[outside]=-rows.sum(0)/len(outside)
        assert abs(rows.sum(0)).max()<1e-9
        for j in range(-1,32):
            for k in range(11):
                bounds=[]
                # Extremize ratio by trying all upper/lower value cutoffs.
                candidates=rows[32*h:32*h+max(j,0),k]
                for cut in [-1.,-.5,0.,.5,1.]:
                    for cmp in [np.less,np.greater]:
                        w=np.ones(n+1)
                        if j>=0:
                            w[32*h+j]=W[j]
                            ix=np.flatnonzero(cmp(candidates,cut))
                            w[32*h+ix]=W[ix]
                        z=(w@rows[:,k])/sum(w)
                        bounds.extend([z-1/32,z+1/32])
                if k>=8:
                    assert all((z>.05)==(j>=8*(k-7)) for z in bounds)
                elif j<0:
                    assert max(bounds)<.05
                else:
                    p=j//8*8+k
                    if p>=j:
                        assert all((z*(-1)**(j//8)>(.05 if p<16 else .14))==(p==j) for z in bounds)
    print("interval corners passed")


def dense():
    # Explicit score matrix and immutable keys, binary local eligibility.
    rng=np.random.default_rng(640)
    H=8
    n=H*H
    loc=np.arange(n)
    full=np.eye(H)[loc//H]
    for m in np.vstack([np.zeros(n),np.eye(n),np.ones(n),rng.integers(0,2,(300,n))]):
        key=m[:,None]*full
        K1=np.vstack([key,np.ones((1,H))*np.log(n)/np.log(8*n)])
        v=np.r_[np.ones(n),-1.]
        for dtype in [np.float16,np.float32,np.float64]:
            def solve(s):
                w=np.exp(s.astype(dtype)).astype(np.float32)
                return (w@v)/w.sum(1)
            a=solve(np.log(8*n)*K1.T)
            act=np.where(a>.5)[0]
            assert np.all(np.abs(a-.5)>.125)
            if len(act):
                K2=np.array([np.vstack([key*(loc[:,None]%H==j),K1[-1]]) for j in range(H)])
                z=solve(np.log(8*n)*(K2@np.eye(H)[act[-1]]))
                assert np.all(np.abs(z-.5)>.125)
                got=act[-1]*H+np.flatnonzero(z>.5)[-1]
            else:
                got=-1
            assert got==max(np.flatnonzero(m),default=-1)
    print("dense dot products",366,"histories, three score/exponential formats")


def random_read():
    # Full normalization, no routing shortcut, immutable outputs.
    m,D,G=16,5,48
    H=6*m
    n=m*D*G
    i=np.arange(n)
    g=i//(m*D)
    j=i//m%D
    bit=2*((i[:,None]>>np.arange(4))&1)-1
    suffix=(j[:,None]>=np.arange(D))
    rng=np.random.default_rng(13)
    tests=0
    for cnt in [0,1,2,7,18,n]:
        for _ in range(3):
            a=np.zeros(n,dtype=bool)
            a[rng.choice(n,cnt,replace=False)]=True
            def head(score,v,dummy,dv):
                w=np.exp(np.log(np.r_[score,dummy]))
                return (w[:-1]@v+w[-1]*dv)/w.sum()
            sel=[]
            for l in range(G):
                on=(g==l)&a
                if head(np.where(on,256*n,1),np.ones(n),16*n,0)>.5:
                    sel.append(l)
            if not cnt:
                assert not sel
                continue
            h=sel[-1]
            on=(g==h)&a
            x=head(np.where(on,256*n*2.**(j-D+1),1),suffix,16*n,0)
            admissible=[p for p in range(D) if (p==0 or x[p]>.375) and (x[p+1:]<=.625).all()]
            assert admissible
            perm=rng.permutation(m)
            for p in admissible:
                votes=[]
                calls=0
                for l in range(p,D):
                    B=min(m,16*m//2**(l-p))
                    for b in range(B):
                        calls+=1
                        yes=on&(j==l)&(perm[i%m]%B==b)
                        z=head(np.where(yes,128*n,1),np.column_stack([np.ones(n),bit]),
                               128*n,np.r_[-1,np.zeros(4)])
                        assert abs(abs(z[0])-1/6)>.125
                        if abs(z[0])<1/6:
                            assert min(abs(z[1:]))>.125
                            votes.append(h*m*D+l*m+int((z[1:]>0)@(2**np.arange(4))))
                assert calls<=H and max(votes)==max(np.flatnonzero(a))
                tests+=1
    print("dense ramp checks (small, full bins)",tests)


def variation():
    # Unrelated direct enumeration of random rows on prefix paths.
    rng=np.random.default_rng(416)
    n=128
    e=1/8
    i=np.arange(n)
    inputs=(i[None,:]<np.arange(65)[:,None]).astype(int)
    for _ in range(200):
        w=np.exp(rng.uniform(0,np.log(256*n),(2,n)))
        v=rng.uniform(-1,1,(2,n,11))
        W=w[inputs,i]
        P=W/W.sum(1,keepdims=True)
        Z=np.einsum('bi,bik->bk',P,v[inputs,i])
        dist=np.abs(np.diff(Z,axis=0)).max(1)
        k=np.arange(64)
        assert np.all(dist<=2*np.maximum(P[k,k],P[k+1,k])+1e-10)
        assert dist.sum()<=4*np.log(1+256*n)
    print("path check",200)


if __name__=='__main__':
    interval()
    dense()
    random_read()
    variation()
