"""Exact finite certificates and independent numerical stress tests."""
from fractions import Fraction as F
from itertools import product
import numpy as np


def cert():
    # In units of (n+1), use baseline one everywhere and these excesses.
    w=[250*F(25,32)**(31-i) for i in range(32)]
    assert 1+1025*max(w)<=256*1024
    rows=[]
    for i,x in enumerate(w):
        other=sum((w[j] for j in range(i) if (i-j)%16==8),F(0))
        good=(x-other)/(1+sum(w[:i+1]))
        bad=0 if i<16 else w[i-16]/(1+w[i-16]+w[8*(i//8)])
        threshold=F(1,20) if i<16 else F(7,50)
        bit=x/(1+sum(w[:i+1]))
        rows.append((good-threshold,threshold-bad,bit-F(1,20)))
    assert min(map(min,rows))>F(1,32)
    print("11-coordinate margins before noise",np.min(np.array(rows,float),axis=0))
    # Wide rival uses one bipolar coordinate per address, dummy all -1.
    w=[256*F(25,29)**(31-i) for i in range(32)]
    lo=min(v/(9+sum(w[:j+1])) for j,v in enumerate(w))
    assert lo-1/F(9216)>F(1,8)
    print("wide radius",float(lo-1/F(9216)))
    # Sharper one-round finite count from the paper.
    for e in [F(1,8),F(1,32)]:
        k=0
        while e*(1-e)**(-k-1)<512:
            k+=1
        print("single-side heavy cap",str(e),k)
        if e==F(1,8):
            assert 2*k*256<32768
    # Small two-round group (four positions).
    w=[256*F(2,5)**i for i in range(3,-1,-1)]
    assert min(x/(9+sum(w[:j+1])) for j,x in enumerate(w))==F(32000,53093)


def cyclic(match,noise):
    # Residues sum to zero. Suffix indicators are centered by assigning
    # a small negative value to every record outside this head's chunk.
    N,n=match.shape
    h=n//32
    i=np.arange(32)
    code=np.column_stack([np.eye(8)[i%8]*(-1.)**(i[:,None]//8),i>=8,i>=16,i>=24])
    assert n>=64 and (code.sum(0)<=n-32).all()
    v=match.reshape(N,h,32)*250*(1.28**(i-31))
    z=(v@code)/(1+v.sum(2,keepdims=True))+noise
    g=(z[:,:,8:]>.05).sum(2)
    pos=g[:,:,None]*8+np.arange(8)
    live=z[:,:,:8]*(-1.)**g[:,:,None]>np.where(g[:,:,None]<2,.05,.14)
    # All suffixes through the last occupied group must be positive.
    return np.where(live,pos+32*np.arange(h)[None,:,None],-1).max((1,2))


def matrix():
    n=1024
    j=np.arange(n)
    rng=np.random.default_rng(23)
    for tag,m in [('prefix',j<=j[:,None]),('random',rng.random((n,n))<.3),
                  ('empty',np.zeros((1,n),bool)),('one',np.eye(n,dtype=bool))]:
        z=rng.choice([-1,1],(len(m),32,11))/32
        expected=np.where(m,j,-1).max(1)
        assert np.array_equal(cyclic(m,z),expected)
        print("cyclic",tag,len(m),"all correct")


def pivot_family():
    # Exact small-state audit at every possible corrupted pivot.
    cnt=0
    for a in product(range(9),repeat=4):
        if not any(a):
            continue
        mass=[x*32*2**j for j,x in enumerate(a)] # m=8
        z=sum(mass)+17
        for p in range(4):
            if p and 8*(sum(mass[p:])+1)<=3*z:
                continue
            if 8*sum(mass[p+1:])>5*z:
                continue
            assert any(a[p:])
            assert all(a[j]*2**(j-p)<=32 for j in range(p,4))
            cnt+=1
    print("admissible pivot certificates",cnt)
    # Check every extreme singleton margin including background leakage.
    for b in [0,3]:
        for k in range(150):
            y=F(128*k+b-128,128*k+b+128)
            for sign in [-1,1]:
                assert (-F(1,6)<y+F(sign,8)<F(1,6))==(k==1)
                if k==1:
                    assert F(128-b,256+b)>F(1,8)


def randomized():
    # One nonempty macroblock, zero or more earlier nonempty macroblocks.
    # Bare local scorer. Use a shared permutation, split by low index bits.
    rng=np.random.default_rng(719)
    m=1024
    D=1+int(np.log2(m))
    H=6*m
    n=(H//2)*m*D
    bits=2*((np.arange(m)[:,None]>>np.arange(D-1))&1)-1
    wins=attempts=0
    for count in [1,2,3,4,7,12,20,60]:
        ids=np.sort(rng.choice(m,count,replace=False))
        for _ in range(180):
            masks=np.zeros((D,m),bool)
            masks[:3]=True
            masks[-1,ids]=True
            # Values are suffix bits and inside-level address. Every level
            # has all addresses, so the background address sum is zero.
            inc=(256*n*2.**(np.arange(D)-D+1)-1)*masks.sum(1)
            tail=(np.arange(D,0,-1)*n/D+inc[::-1].cumsum()[::-1])/(17*n+inc.sum())
            pivots=[p for p in range(D) if (p==0 or tail[p]>.375)
                    and np.all(tail[p+1:]<=.625)]
            assert pivots
            perm=rng.permutation(m)
            ok=True
            for p in pivots:
                bins=min(m,16*m//2**(D-1-p))
                cell=perm[ids]%bins
                bucket=cell[-1]
                target=ids[cell==bucket]
                k=len(target)
                den=128*n+(n-k)+128*n*k
                y=1-256*n/den
                assert (abs(y)<1/6)==(k==1)
                if k==1:
                    v=(128*n-1)*bits[target].sum(0)/den
                    assert np.all(v*bits[ids[-1]]>.125)
                ok &= k==1
            wins+=ok
            attempts+=1
    print("nested, all admissible pivots",wins,attempts)
    assert wins>.75*attempts


def circle():
    # Actual rank-two keys, no additive positional bias or mask.
    for H in [16,256,4096,65536,2**24,2**80,2**150]:
        B=np.log(float(256*H))
        G=max(2,1+int(np.pi*np.sqrt(B)/10))
        theta=np.linspace(0,np.pi/2,G)
        k=np.stack([np.sin(theta),np.cos(theta)],1)
        n=G*H
        gram=k@k.T
        logits=np.log(float(256*n))*gram
        rival=np.exp(logits)*(1-np.eye(G))
        leak=rival.sum(1).max()
        assert leak/n<.3
        print("rank two",H,G,"off-target mass / n",round(leak/n,6))


if __name__=="__main__":
    cert()
    matrix()
    pivot_family()
    randomized()
    circle()
