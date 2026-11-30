"""Replay finite checks and optionally rebuild the Lean modules in clean directories."""
import argparse
import csv
import hashlib
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
DISK=ROOT/'disk'
def run(args,cwd=ROOT,env=None):
    subprocess.run(list(map(str,args)),check=True,cwd=cwd,env=env)

def pin_checks():
    manifest={r['path']:r['git_blob'] for r in csv.DictReader(
        (ROOT/'provenance/sources.tsv').read_text().splitlines(),delimiter='\t')}
    sources={"native/upstream/LogFloor.lean":"formal_artifacts/LogFloor.lean",
        "native/upstream/RawEndpoint.lean":"formal_artifacts/RawEndpoint.lean",
        "native/upstream/ClosedAdapter.lean":"part-3/formal_artifacts/upstream/ClosedAdapter.lean",
        "upstream/attachment_evaluator.py":"part-3/checks/upstream/attachment_evaluator.py",
        "upstream/disk_certificate.py":"part-3/checks/upstream/disk_certificate.py",
        "upstream/CompilerSemantics.lean":"Riemann/CompilerSemantics.lean",
        "upstream/ArithmeticReading.lean":"Riemann/ArithmeticReading.lean"}
    for local,suffix in sources.items():
        expected,=[v for k,v in manifest.items() if k.endswith(suffix)]
        data=(ROOT/local).read_bytes()
        assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==expected,local
    sem=(ROOT/'upstream/CompilerSemantics.lean').read_text().split('\n',1)[1].strip()
    arithmetic=(ROOT/'upstream/ArithmeticReading.lean').read_text().split('\n',1)[1]
    end='maximum_prefix, Nat.min_eq_right (Nat.log2_le_self _)]'
    arithmetic=arithmetic[:arithmetic.index(end)+len(end)].strip()
    compiled=(DISK/'ArithmeticBase.lean').read_text()
    assert sem in compiled and arithmetic in compiled
    print('Seven current Git blob pins and both semantic source excerpts passed.',flush=True)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--lean',action='store_true')
    args=parser.parse_args()
    if not __debug__:
        raise SystemExit('Run without Python optimization: checks use assert.')
    pin_checks()
    spec=importlib.util.spec_from_file_location('disk_emit',DISK/'emit.py')
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    assert mod.generate()==(DISK/'DiskProgram.lean').read_text()
    for folder in ('checks','classes','selmer'):
        for path in sorted((ROOT/folder).glob('*.py')):
            run([sys.executable,'-B',path])
    with tempfile.TemporaryDirectory(prefix='ipra-grh-') as td:
        tmp=Path(td)
        run([sys.executable,'-B',DISK/'crosscheck.py','--write-vectors',tmp/'DiskVectors.lean'])
        assert (tmp/'DiskVectors.lean').read_bytes()==(DISK/'DiskVectors.lean').read_bytes()
        if args.lean:
            lean=shutil.which(os.environ.get('LEAN','lean'))
            if not lean:
                raise SystemExit('Lean 4.32.0 is required for --lean.')
            run([sys.executable,'-B',ROOT/'native/replay.py'],env={**os.environ,'LEAN':lean})
            mods=['ClosedAdapter','ArithmeticBase','DiskCore','DiskProgram','DiskBridge','MirrorCore']
            env={**os.environ,'LEAN_PATH':str(tmp)}
            for name in mods:
                where={'ClosedAdapter':ROOT/'native/upstream','MirrorCore':ROOT/'selmer'}.get(name,DISK)
                shutil.copy(where/(name+'.lean'),tmp)
                r=subprocess.run([lean,'-o',name+'.olean',name+'.lean'],cwd=tmp,
                                 env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
                print(r.stdout,end='',flush=True); r.check_returncode()
                if 'sorryAx' in r.stdout:
                    raise SystemExit('Unexpected proof placeholder in '+name)
                print('Built '+name,flush=True)
            run([lean,'DiskVectors.lean'],cwd=tmp,env=env)
    print('All requested replays passed.',flush=True)
if __name__=='__main__':
    main()
