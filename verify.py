"""Verify a distribution. Run from the directory containing SHA256SUMS."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile
import json


def run(*args):
    print('running',*map(str,args),flush=True)
    data=subprocess.check_output([sys.executable,'-B','-X','utf8',*args],text=True,encoding='utf8')
    return data


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    ap=argparse.ArgumentParser()
    ap.add_argument('--train',action='store_true')
    ap.add_argument('--text',type=Path,metavar='CACHE')
    ap.add_argument('--pdf',action='store_true')
    cfg=ap.parse_args()
    for line in Path('SHA256SUMS').read_text().splitlines():
        digest,f=line.split('  ',1)
        if hashlib.sha256(Path(f).read_bytes()).hexdigest()!=digest:
            raise RuntimeError(f)
    print('manifest OK')
    for f in ['check','audit','controls','narrow']:
        output=run(f+'.py')
        if f in ['check','audit']:
            print(output.strip())
        else:
            print('archived numerical output matches',output.strip()==Path(f+'.log').read_text().strip())
    for f in ['learn','network','dense']:
        n=Path(f+'.jsonl')
        lines=[json.loads(x) for x in n.read_text().splitlines()]
        assert len(lines)==33
        assert sum(x.get('N',0) for x in lines)==(5184 if f=='learn' else 13824)
    run('summary.py')
    for name in ['network','dense']:
        run('network_summary.py',name+'.jsonl')
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        if cfg.train:
            for name in ['learn','network','dense']:
                out=root/(name+'.jsonl')
                args=['learn.py'] if name=='learn' else ['network.py']
                if name=='dense':
                    args.append('--dense')
                out.write_text(run(*args),encoding='utf8')
                audit=['summary.py'] if name=='learn' else ['network_summary.py',name+'.jsonl']
                print(run(*audit,out).splitlines()[-1])
        if cfg.text:
            for name in ['text','transfer']:
                output=run(name+'.py',cfg.text)
                print(output)
                assert output.strip()==Path(name+'.log').read_text().strip()
        if cfg.pdf:
            import shutil
            for f in ['paper.tex','typeset.py','build.py','check_pdf.py']:
                shutil.copyfile(f,root/f)
            if Path('jmlr2e.sty').is_file():
                shutil.copyfile('jmlr2e.sty',root/'jmlr2e.sty')
            print(run(root/'typeset.py'))
            print(run(root/'check_pdf.py'))
            print('PDF byte match',Path('paper.pdf').read_bytes()==(root/'paper.pdf').read_bytes())
    print('PASS. Compare printed numerical and PDF diagnostics for platform variation.')


if __name__=='__main__':
    main()
