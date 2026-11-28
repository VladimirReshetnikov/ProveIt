"""Replay the new declarations and the exact three Cauchy--Binet prerequisites.
Run with the pinned GRH project root as argument in the pinned mathlib environment.
The script requires lean and leanchecker from the project toolchain on PATH.
"""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(sys.argv[1]).resolve()
source = (root / 'src/Lib/General/LinearAlgebra/MinorProducts.lean').read_text()
raw = source.encode()
digest = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
if digest != 'd401a6cc91cf032191f2a022f038fe4f4a886f54':
    raise SystemExit(f'Unexpected MinorProducts.lean blob {digest}')
print('Pinned MinorProducts.lean blob:', digest, flush=True)
start = source.index('/-- The elements of a set of `k` indices')
end = source.index('/-- The determinant of the matrix with columns', start)
header = '''import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix Finset Set.powersetCard
namespace New
variable {R I L N c : Type} [CommRing R] {k : ℕ}
'''
with tempfile.TemporaryDirectory() as temp:
    tmp = Path(temp)
    env = os.environ.copy()
    env['LEAN_PATH'] = f"{tmp}:" + env.get('LEAN_PATH', '')
    target = Path(__file__).resolve().parents[1] / 'PluckerSector.lean'
    (tmp / 'PinnedBinet.lean').write_text(header + source[start:end] + '\nend New\n')
    (tmp / 'PluckerSector.lean').write_text(target.read_text().replace(
        'import Lib.General.LinearAlgebra.MinorProducts', 'import PinnedBinet'))
    for aux in ['BernoulliMajority.lean','FullIntegrand.lean']:
        (tmp / aux).write_text((target.parent / aux).read_text())
    for mod in ['PinnedBinet', 'PluckerSector', 'BernoulliMajority', 'FullIntegrand']:
        subprocess.run(['lean', '-o', mod+'.olean', mod+'.lean'], cwd=tmp, env=env, check=True)
        subprocess.run(['leanchecker', mod], cwd=tmp, env=env, check=True)
        print(f'Elaboration and leanchecker replay passed for {mod}', flush=True)
