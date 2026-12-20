from statistics import median
from pathlib import Path
import sys
import json

def summarize(file):
    rows=[json.loads(x) for x in Path(file).read_text().splitlines()]
    for n in [64,256,1024]:
        for c in [1,8,24]:
            x=[r['counts'] for r in rows if r.get('n')==n and r['hits']==c]
            assert len(x)==3
            print(n,c,list(map(sum,zip(*x))),'paired differences',[b-a for a,b,*_ in x])
    print('median us',list(map(median,zip(*(x['us'] for x in rows if 'us' in x)))))
    print('train',[(x['parameters'],x['train_s']) for x in rows if 'parameters' in x])
    return [x for x in rows if 'counts' in x]

if __name__=='__main__':
    v=summarize(sys.argv[1] if len(sys.argv)>1 else 'network.jsonl')
    if len(sys.argv)>2:
        assert v==summarize(sys.argv[2])
        print('all counts match')
