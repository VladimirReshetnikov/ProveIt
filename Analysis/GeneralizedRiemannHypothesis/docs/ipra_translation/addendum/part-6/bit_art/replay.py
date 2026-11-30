"""Rebuild the pinned floor and endpoint modules with the additive floor supplement."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile

here=Path(__file__).resolve().parent
pins=json.loads((here/'inputs.json').read_text())
lean=shutil.which(os.environ.get('LEAN','lean'))
if not lean:
    raise SystemExit('Set LEAN to the Lean 4.32.0 executable.')
version=subprocess.check_output([lean,'--version'],text=True).strip()
if 'version 4.32.0,' not in version:
    raise SystemExit(version)
print(version,flush=True)
expected={'bufferedEnclosures','bufferedProducts','packet_from_buffered_budgets'}
found=set()
with tempfile.TemporaryDirectory() as tmp:
    root=Path(tmp)
    for name,digest in pins['git_blobs'].items():
        f=here/'upstream'/Path(name).name
        data=f.read_bytes()
        if hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()!=digest:
            raise ValueError('Upstream source mismatch: '+name)
        if f.stem=='LogFloor':
            # The addition reuses three private lemmas in the original module.
            data+=b'\n'+(here/'FloorBudget.inc.lean').read_bytes()
        (root/f.name).write_bytes(data)
    print(f'{len(pins["git_blobs"])} verbatim sources verified at {pins["revision"]}.',flush=True)
    shutil.copy2(here/'EndpointBudget.lean', root/'EndpointBudget.lean')
    env=dict(os.environ,LEAN_PATH=str(root))
    for mod in [Path(name).stem for name in pins['git_blobs']]+['EndpointBudget']:
        p=subprocess.run([lean,'-o',mod+'.olean',mod+'.lean'],cwd=root,env=env,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if p.returncode or 'sorryAx' in p.stdout:
            raise RuntimeError(p.stdout)
        for name,ax in re.findall(r"'GRHPort.LogFloor\.(\w+)' depends on axioms: \[([^]]*)\]",p.stdout):
            if name in expected:
                if set(ax.split(', '))!={'propext','Quot.sound'}:
                    raise RuntimeError('Unexpected axioms '+ax)
                found.add(name)
                print(name+' ['+ax+']',flush=True)
if found!=expected:
    raise RuntimeError('Missing declaration audits: '+str(expected-found))
print('Scalar enclosure, literal product, and closed-endpoint receivers passed.')
