"""Stress the ideal, unclipped race in log space, independently of retrieval."""
import numpy as np

def race(D,logp,rng):
    rates=np.arange(D)+logp/128
    n=20000
    times=np.log2(rng.random((n,D)))-rates
    win=times.argmin(1)
    ratio=np.exp2(-128*(times-times.min(1)[:,None])).sum(1)-1
    assert np.all(ratio>=0)
    ell=np.arange(D)[None,:]-win[:,None]
    bad=((ell>16)&(logp[None,:]>-ell)).any(1)
    print(D,'mean rival ratio',round(ratio.mean(),6),'failures',int((ratio>.1).sum()),
          'pivot tail violations',int(bad.sum()),'trials',n)

if __name__=='__main__':
    rng=np.random.default_rng(411)
    for D in [20,64,128]:
        for lp in [np.zeros(D),-128*np.arange(D),-rng.uniform(0,512,size=D)]:
            race(D,lp,rng)
        bins=[2.**min(0,16-l) for l in range(D)]
        cost=sum(x*(1+max(0,l-16)) for l,x in enumerate(bins))
        assert cost<=20
