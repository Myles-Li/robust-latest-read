"""Non-generative tests on BANKING77 and LongMemEval. Provide a cache directory.
Data are downloaded only on invocation of this file. No data bundled."""
import argparse
import hashlib
import io
import json
import re
import urllib.request
from pathlib import Path
from learn import last, hazard, sparse, route
import numpy as np
import pandas as pd
from sklearn.svm import LinearSVC
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.pipeline import FeatureUnion
from check import cyclic


def fetch(root,file,url,digest):
    path=root/file
    if not path.exists():
        with urllib.request.urlopen(url,timeout=120) as r:
            data=r.read()
        assert hashlib.sha256(data).hexdigest()==digest
        path.write_bytes(data)
    b=path.read_bytes()
    assert hashlib.sha256(b).hexdigest()==digest
    return b


def bank(root):
    url='https://huggingface.co/datasets/PolyAI/banking77/resolve/1846984189f2bc0ac51c6fc3a600fa9e1714e0c6/data/{}-00000-of-00001.parquet'
    digests=['8dc89b87a188509c42cce5a086e8f7c1ff4a225bdd9ae3f23e6cdfa5806e363a',
             '1f40f777c33f0edfa6c530ff84fe2878db6490838c12d22d036f626948905341']
    tr,te=[pd.read_parquet(io.BytesIO(fetch(root,'b77-'+s+'.parquet',url.format(s),d)))
           for s,d in zip(['train','test'],digests)]
    v=FeatureUnion([('w',TfidfVectorizer(ngram_range=(1,2),sublinear_tf=True,min_df=2)),
        ('c',TfidfVectorizer(analyzer='char_wb',ngram_range=(3,5),min_df=2,sublinear_tf=True))])
    clf=LinearSVC(C=1.,dual=True,random_state=42,max_iter=1500)
    clf.fit(v.fit_transform(tr.text),tr.label)
    s=clf.decision_function(v.transform(te.text))
    y=te.label.to_numpy()
    pred=s.argmax(1)
    ids=np.array([np.flatnonzero(y==k) for k in range(77)])
    print('classifier',len(tr),len(te),int((pred==y).sum()))
    for seed in [412,638,957]:
        rng=np.random.default_rng(seed)
        n=1024
        N=640
        row=np.arange(N)
        q=rng.integers(77,size=N)
        u=rng.integers(40,size=N)
        query=ids[q,u]
        seq=rng.integers(len(y),size=(N,n))
        while (bad:=y[seq]==q[:,None]).any():
            seq[bad]=rng.integers(len(y),size=bad.sum())
        counts=rng.choice([1,3,8,20],N)
        for i,k in enumerate(counts):
            col=rng.choice(n,k,replace=False)
            src=rng.choice(39,k,replace=False)
            seq[i,col]=ids[q[i],src+(src>=u[i])]
        match=pred[seq]==pred[query,None]
        true=y[seq]==q[:,None]
        loc=last(true)
        hard=last(match)
        p=np.exp(16*(s-s.max(1,keepdims=True)))
        p/=p.sum(1,keepdims=True)
        prob=np.vstack([p[seq[i]]@p[query[i]] for i in row]).clip(1e-100,1-1e-13)
        z=np.log(prob)-np.log1p(-prob)
        val=rng.integers(4,size=seq.shape)
        noise=rng.uniform(-1/32,1/32,size=(N,32,15))
        two,answer=route(match,val,noise,True)
        assert np.array_equal(two,hard)
        assert np.array_equal(cyclic(match,noise[:,:,:11]),hard)
        assert np.array_equal(answer,np.where(hard>=0,val[row,hard],-1))
        readers={'hard':hard,'two':two,'stick':hazard(z),'sieve2':hazard(z,sparse(z)),
                 'softTwo':route(prob,val,noise,True,soft=True)[0],
                 'top':prob.argmax(1),'softThreshold':last(prob>.5)}
        print('bank',seed,'query correct',int((pred[query]==q).sum()),'earlier/none',int((hard<loc).sum()),
              'later',int((hard>loc).sum()),'wrong-key later',int(((hard>loc)&~true[row,hard]).sum()),
              'direct payload',int((answer==val[row,loc]).sum()),'position',
              {k:int((x==loc).sum()) for k,x in readers.items()})
        i=int(np.flatnonzero((hard>loc)&(pred[query]==q))[0])
        print('failure seed, row, query row, true position, chosen, selected sentence row',
              seed,i,query[i],loc[i],hard[i],seq[i,hard[i]])


def memory(root):
    url='https://huggingface.co/datasets/xiaowu0162/longmemeval-cleaned/resolve/98d7416c24c778c2fee6e6f3006e7a073259d48f/longmemeval_oracle.json'
    data=json.loads(fetch(root,'mem8.tmp',url,'821a2034d219ab45846873dd14c14f12cfe7776e73527a483f9dac095d38620c'))
    rows=[r for r in data if r['question_type']=='knowledge-update' and not r['question_id'].endswith('_abs')]
    def words(s):
        return ' '+' '.join(re.findall(r'\w+',str(s).lower()))+' '
    results=[]
    for r in rows:
        items=[(j,t['content'],t.get('has_answer',False)) for j,s in enumerate(r['haystack_sessions'])
               for t in s if t['role']=='user']
        mat=TfidfVectorizer(stop_words='english',ngram_range=(1,2)).fit_transform([r['question']]+[i[1] for i in items])
        sc=(mat[1:]@mat[0].T).toarray().ravel()
        flagged=[i for i,t in enumerate(items) if t[2]]
        logit=24*sc[None,:]-3
        chosen=[sc.argmax(),len(sc)-1,hazard(logit)[0],hazard(logit,sparse(logit))[0],
                max(flagged,key=lambda i:sc[i]),max(flagged)]
        results.append([[int(items[i][2] and items[i][0]==1),int(items[i][2] and items[i][0]==0),
                         int(words(r['answer']) in words(items[i][1]))] for i in chosen])
    print('memory N',len(rows),'top,last,stick,sieve2,oracle-top,oracle-last (new,old,literal substring)',
          np.sum(results,axis=0).tolist())


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('cache',type=Path)
    path=ap.parse_args().cache
    path.mkdir(parents=True,exist_ok=True)
    bank(path)
    memory(path)
