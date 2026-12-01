#!/usr/bin/env python3
"""Build the exact object-theory floor certificates from pinned source in a fresh directory."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
UPSTREAM = HERE / 'upstream'
MODULES = ('ClosedAdapter', 'ObjectEndpoint', 'PacketEndpoint', 'OptionalRoot', 'FactorScan', 'UnitMask',
           'FirstLayer', 'LinearDivisors', 'QuotientEdge', 'ResidueWord', 'LogFloor', 'RawEndpoint', 'UnitDegree')
AUDIT = {'logFloorLower', 'logFloorUpper', 'logFloorZero', 'primeProductPositive',
         'primeProductFloors', 'rawSigned'}

def main():
    pins = json.loads((UPSTREAM / 'pins.json').read_text())
    for rel, expected in pins['blobs'].items():
        data = (UPSTREAM / rel).read_bytes()
        actual = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        if actual != expected:
            raise ValueError(f'Git blob mismatch for {rel}')
    adapter = (UPSTREAM / 'ClosedAdapter.lean').read_text()
    for name in ('PacketLanguage', 'PolynomialCode'):
        src = (UPSTREAM / 'sources' / (name + '.lean')).read_text()
        if src[src.index('namespace LeanProofs'):] not in adapter:
            raise ValueError(f'Compiled definitions differ from upstream {name}')
    lean = shutil.which(os.environ.get('LEAN', 'lean'))
    if lean is None:
        raise SystemExit('Set LEAN to the Lean 4.32.0 executable.')
    print(subprocess.check_output([lean, '--version'], text=True).strip(), flush=True)
    print(f'Checked {len(pins["blobs"])} upstream blobs at {pins["commit"]}.', flush=True)
    with tempfile.TemporaryDirectory(prefix='ipra-floors-') as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for name in MODULES:
            src = (HERE if name in ('LogFloor','RawEndpoint','UnitDegree') else UPSTREAM) / (name + '.lean')
            shutil.copyfile(src, Path(tmp) / src.name)
            proc = subprocess.run([lean, '-o', name + '.olean', src.name],
                                  env=env, cwd=tmp, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            if proc.returncode:
                raise SystemExit(proc.stdout)
            print(f'Built {src.name}', flush=True)
            if name in ('LogFloor','RawEndpoint','UnitDegree'):
                found = re.findall(r"'GRHPort\.(?:LogFloor|UnitDegree)\.(\w+)' depends on axioms: \[([^]]*)\]", proc.stdout)
                expected = {'LogFloor': AUDIT, 'RawEndpoint': {'packet_from_raw_products'},
                            'UnitDegree': {'quotientOne','quotientBelow','factorUnit','zetaRootDegree','zetaRootDegreeAll'}}[name]
                if set(dict(found)) != expected or any(set(a.split(', ')) != {'propext','Quot.sound'} for _,a in found):
                    raise ValueError('Unexpected theorem set or axioms: '+proc.stdout)
                print(proc.stdout, end='')
    print('PASS')
if __name__ == '__main__':
    main()
