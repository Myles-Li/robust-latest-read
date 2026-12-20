"""Run with a built mathlib v4.33.1 checkout or a Lake project using it."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
import shutil
import re

modules='Path Budget Rounds Separation Local Mask Charges Obstruction Blocks Random Geometry Narrow Permutation Finite Certificates'.split()
project=Path(sys.argv[1]).resolve()
root=Path(__file__).resolve().parent
env=os.environ.copy()
env['LEAN_NUM_THREADS']='2'

def lake(*args):
    return subprocess.check_output(['lake','env',*args],cwd=project,env=env,text=True).strip()

def run(*args):
    p=subprocess.run(args,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                     encoding='utf8',errors='replace')
    print(p.stdout.strip(),flush=True)
    if p.returncode or 'sorry' in p.stdout or 'warning:' in p.stdout or 'error:' in p.stdout:
        raise RuntimeError(args[0])
    return p.stdout

# Resolve the binary and search paths inside the project, before changing cwd.
lean=Path(lake('lean','--print-prefix'))/'bin'
env['PATH']=str(lean)+os.pathsep+env['PATH']
code='import os; print(os.environ["LEAN_PATH"])'
deps=lake(sys.executable,'-c',code)
with TemporaryDirectory(prefix='last-read-') as tmp:
    work=Path(tmp)
    env['LEAN_PATH']=os.pathsep.join([tmp]+[str((project/p).resolve()) for p in deps.split(os.pathsep) if p])
    assert 'version 4.33.1' in run('lean','--version')
    for name in modules:
        f=name+'.lean'
        src=(root/f).read_text(encoding='utf8')
        if re.search(r'\b(sorry|admit|axiom|native_decide)\b',src):
            raise RuntimeError(f)
        shutil.copyfile(root/f,work/f)
        print('check',f,flush=True)
        out=run('lean','-j2','-o',name+'.olean',f)
        assert out.count('depends on axioms')+out.count('does not depend on any axioms')==src.count('#print axioms')
    if '--replay' in sys.argv[2:]:
        for name in modules:
            report=run('leanchecker','-v',name)
            assert 'replaying '+name in report
    print('PASS',len(modules),'modules')
