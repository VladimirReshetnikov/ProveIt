"""Rebuild the two closed local-factor inequalities against the ProveIt root project."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('checkout', type=Path)
parser.add_argument('--lake', default='lake')
args = parser.parse_args()
root = args.checkout.resolve()
subprocess.run([sys.executable, str(HERE/'generate.py')], check=True)
subprocess.run([args.lake, 'build', 'IPRADerivations.Core.Tactic:olean',
                'IPRADerivations.Core.Order:olean'], cwd=root, check=True)
lean_path = subprocess.check_output([args.lake, 'env', 'printenv', 'LEAN_PATH'], cwd=root, text=True).strip()
prefix = subprocess.check_output([args.lake, 'env', 'lean', '--print-prefix'], cwd=root, text=True).strip()
lean = str(Path(prefix)/'bin/lean')
version = subprocess.check_output([lean, '--version'], text=True).strip()
if 'version 4.32.0,' not in version:
    raise RuntimeError(version)
print(version)
with tempfile.TemporaryDirectory() as tmp:
    log = subprocess.check_output([lean, '-s', '65536', '-o', str(Path(tmp)/'EulerEntry.olean'),
                                  'EulerEntry.lean'], cwd=HERE, text=True, env=dict(os.environ, LEAN_PATH=lean_path))
    found = dict(re.findall(r"'GRHPort\.EulerEntry\.(\w+)' depends on axioms: \[([^]]*)\]", log))
    if set(found) != {'positive_phase_closed', 'negative_phase_closed'}:
        raise ValueError(log)
    for name, axioms in found.items():
        if set(axioms.split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
            raise ValueError(log)
        print(name, axioms)
