"""Rebuild the object induction rule over the verbatim, pinned standalone modules."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile

here=Path(__file__).resolve().parent
lean=shutil.which(os.environ.get('LEAN','lean'))
if not lean:
    raise SystemExit('Set LEAN to the Lean 4.32.0 compiler.')
version=subprocess.check_output([lean,'--version'],text=True).strip()
if 'version 4.32.0,' not in version:
    raise SystemExit(f'Expected Lean 4.32.0, got {version}')
print(version,flush=True)
pins=json.loads((here/'inputs.json').read_text())
with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    mods=[]
    for name,expected in pins['git_blobs'].items():
        f=here/'upstream'/Path(name).name
        data=f.read_bytes()
        actual=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()
        if actual!=expected:
            raise ValueError('Input blob mismatch: '+name)
        if f.suffix=='.lean':
            mods.append(f)
    print(f'{len(mods)} verbatim Lean imports verified against Git blobs at {pins["revision"]}.',flush=True)
    env=dict(os.environ,LEAN_PATH=str(work))
    for f in mods+[here/'DiskIteration.lean']:
        shutil.copyfile(f,work/f.name)
        p=subprocess.run([lean,'-o',f.stem+'.olean',f.name],cwd=work,env=env,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if p.returncode or 'sorryAx' in p.stdout:
            raise RuntimeError(p.stdout)
        if f.stem=='DiskIteration':
            found=dict(re.findall(r"'GRHPort.DiskIteration\.(\w+)' depends on axioms: \[([^]]*)\]",p.stdout))
            want=dict.fromkeys(('stateZero','stateNext','iterateAccepted','closedIteration'),'propext, Quot.sound')
            want['diskIterate']=want['closedDiskIteration']='propext, Classical.choice, Quot.sound'
            if found!=want:
                raise ValueError('Unexpected declaration audits: '+str(found))
            print(p.stdout,end='')
print('Six declarations compiled; the analytic one-step preservation premise is explicit.')
