"""Verify source checksums or replay the archived checks. Python 3.10+."""
import argparse
from pathlib import Path
import subprocess
import hashlib
import json
import os
import sys
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--lean-project', type=Path, help='Path of the prepared goldbach-proofs/lean directory')
parser.add_argument('--certificates', action='store_true', help='Replay the Python and Node checks')
options = parser.parse_args()
sources = json.loads((here / 'verification' / 'lean-sources.json').read_text('utf8'))
def source(m):
    return (here/'lean'/Path(*m.split('.'))).with_suffix('.lean')

for m, digest in sources.items():
    if hashlib.sha256(source(m).read_bytes()).hexdigest()!=digest:
        raise SystemExit(f'Lean source checksum mismatch: {m}')
print('Lean source hashes verified:',len(sources),flush=True)
if options.certificates:
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
        raise SystemExit('Enable Python assertions before checking certificates.')
    for dr,name in [('sieve','generate.py --check'),('sieve','barrier.py'),('sieve','transfer.py'),
                    ('boxes','check-p4.js'),('boxes','check-p35.js'),('moments','check_obstruction.py'),
                    ('moments','check_three.py'),('moments','check_joint_parity.py')]:
        cmd=([sys.executable,'-B'] if '.py' in name else ['node'])+name.split()
        print(f'methods/{dr}/{name}',flush=True)
        subprocess.run(cmd,cwd=here/'methods'/dr,check=True)
if options.lean_project:
    cwd = options.lean_project.resolve(strict=True)
    if (cwd/'lean-toolchain').read_text().strip() != (here/'lean-toolchain').read_text().strip():
        raise SystemExit('Project toolchain differs from this archive.')
    env = os.environ.copy()
    raw = subprocess.check_output(['lake','env',sys.executable,'-c',
        'import os;print(os.environ["LEAN_PATH"])'],cwd=cwd,text=True)
    roots = raw.strip().splitlines()[-1]
    env['LEAN_NUM_THREADS']='3'
    with tempfile.TemporaryDirectory(prefix='double-chen-') as cache:
        env['LEAN_PATH']=cache+os.pathsep+roots
        subprocess.run(['lean','--version'],cwd=cwd,env=env,check=True)
        for m in sources:
            obj=(Path(cache)/Path(*m.split('.'))).with_suffix('.olean')
            obj.parent.mkdir(exist_ok=True,parents=True)
            print('Checking',m,flush=True)
            subprocess.run(['lean','--root='+str(here/'lean'),'--tstack=131072',
                 '-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxHeartbeats=4000000',
                 '-o',str(obj),str(source(m))],cwd=cwd,env=env,check=True)
