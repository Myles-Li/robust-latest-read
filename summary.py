from statistics import median
import json
from pathlib import Path

def read(p):
    rows=[json.loads(x) for x in Path(p).read_text().splitlines()]
    for n in [64,256,1024]:
        for c in [1,8,-1]:
            r=[x for x in rows if x.get('n')==n and x['count']==c]
            assert len(r)==3
            print(n,c,*[sum(x[k] for x in r) for k in ['N','true_hits','FP','FN','miss','earlier','later']])
            for k in ['position','value_with_lookup','value_direct']:
                print(k,{name:sum(x[k][name] for x in r) for name in r[0][k]})
    times=[x['batch16_us_p10_median_p90'] for x in rows if 'batch16_us_p10_median_p90' in x]
    print('us/batch', {k:median(z[k][1] for z in times) for k in times[0]})
    print('train_s',[x['train_s'] for x in rows if 'train_s' in x])
    return [{k:v for k,v in x.items() if k!='train_s'} for x in rows if 'seed' in x]

if __name__=='__main__':
    import sys
    a=read('learn.jsonl')
    if len(sys.argv)>1:
        assert a==read(sys.argv[1])
        print('all non-timing results match')
