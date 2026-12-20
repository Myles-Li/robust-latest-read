"""Held-out intent transfer. Run text.py first to cache the pinned data."""
from learn import last, route, hazard, sparse
from check import cyclic
import numpy as np
import pandas as pd
import sys
from pathlib import Path
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.linear_model import LogisticRegression
from hashlib import sha256

def load(root,k,h):
    p=root/('b77-'+k+'.parquet')
    assert sha256(p.read_bytes()).hexdigest()==h
    return pd.read_parquet(p)


def run(root):
    train=load(root,'train','8dc89b87a188509c42cce5a086e8f7c1ff4a225bdd9ae3f23e6cdfa5806e363a')
    test=load(root,'test','1f40f777c33f0edfa6c530ff84fe2878db6490838c12d22d036f626948905341')
    a=train[train.label<60]
    t=test[test.label>=60]
    assert not set(a.text)&set(t.text)
    labels=a.label.to_numpy()
    target=t.label.to_numpy()
    rng=np.random.default_rng(407)
    i=rng.integers(len(a),size=24000)
    pos=np.arange(len(i))%2==0
    j=rng.integers(len(a),size=len(i))
    while (bad:=((labels[i]==labels[j])!=pos)|(i==j)).any():
        j[bad]=rng.integers(len(a),size=bad.sum())
    features=[]
    grid=[]
    for v in [TfidfVectorizer(ngram_range=(1,2)),TfidfVectorizer(analyzer='char_wb',ngram_range=(3,5))]:
        tr=v.fit_transform(a.text)
        te=v.transform(t.text)
        features.append(np.asarray(tr[i].multiply(tr[j]).sum(1)).ravel())
        grid.append((te@te.T).toarray())
    clf=LogisticRegression(C=10).fit(np.stack(features,axis=1),pos)
    z=clf.decision_function(np.stack(grid,axis=2).reshape(-1,2)).reshape(len(t),len(t))
    print('training and evaluation sizes',len(a),len(t),'parameters',clf.coef_,clf.intercept_)
    for n in [64,1024]:
        N=len(t)
        ids=np.arange(N)
        samples=rng.integers(N,size=(N,n))
        while (bad:=target[samples]==target[:,None]).any():
            samples[bad]=rng.integers(N,size=bad.sum())
        for q in ids:
            candidates=ids[(target==target[q])&(ids!=q)]
            samples[q,rng.choice(n,8,replace=False)]=rng.choice(candidates,8,replace=False)
        truth=last(target[samples]==target[:,None])
        logit=z[ids[:,None],samples]
        mask=logit>2
        payload=rng.integers(4,size=samples.shape)
        noise=rng.uniform(-1/32,1/32,(N,int(np.sqrt(n)),5+(n-1).bit_length()))
        loc,direct=route(mask,payload,noise,True)
        assert np.array_equal(loc,last(mask))
        if n==1024:
            assert np.array_equal(loc,cyclic(mask,noise[:,:,:11]))
        guesses={'hard2':loc,'top':logit.argmax(1),'stick':hazard(logit-2),
                 'sieve':hazard(logit,sparse(logit)),'last0':last(logit>0)}
        print(n,'positions',{k:int((g==truth).sum()) for k,g in guesses.items()},
              'payload',int((direct==payload[ids,truth]).sum()),'later',int((loc>truth).sum()),
              'no hit',int((loc<0).sum()))
        k=int(np.flatnonzero(loc>truth)[0])
        print('error query, target slot, chosen slot, chosen row in held-out table',
              k,truth[k],loc[k],samples[k,loc[k]])


if __name__=='__main__':
    run(Path(sys.argv[1]))
