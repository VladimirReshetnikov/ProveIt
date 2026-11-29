#!/usr/bin/env python3
"""Compile the standalone kernel estimate using an already-built matching Mathlib.

Example:
  python3 verify_core.py --lean /path/to/lean --mathlib /path/to/mathlib4

This script never runs lake or modifies Mathlib. It checks both elaboration and
printed axiom dependencies. It does not build or validate the GRH repository.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

p = argparse.ArgumentParser()
p.add_argument('--lean', required=True, type=Path)
p.add_argument('--mathlib', required=True, type=Path)
p.add_argument('--output', type=Path, default=Path('verification.json'))
a = p.parse_args()
here = Path(__file__).resolve().parent
proofs = here.parent / 'proofs'
mathlib = a.mathlib.resolve()
work = tempfile.TemporaryDirectory(prefix='grh-kernel-certificate-')
build = Path(work.name)
paths = [build, mathlib / '.lake/build/lib/lean']
packages = mathlib / '.lake/packages'
if packages.is_dir():
    paths.extend(sorted(x / '.lake/build/lib/lean' for x in packages.iterdir()
                        if (x / '.lake/build/lib/lean').is_dir()))
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join(map(str, paths))
commands = [
    [str(a.lean.resolve()), '-o', str(build / 'KernelCodimension.olean'),
     str(proofs / 'KernelCodimension.lean')],
    [str(a.lean.resolve()), str(proofs / 'KernelCodimensionAxioms.lean')],
]
records = []
for cmd in commands:
    r = subprocess.run(cmd, cwd=proofs, env=env, text=True, capture_output=True)
    item = dict(command=cmd, returncode=r.returncode, stdout=r.stdout, stderr=r.stderr)
    records.append(item)
    print(r.stdout, end='')
    print(r.stderr, end='')
    if r.returncode:
        break
report = dict(LEAN_PATH=env['LEAN_PATH'], checks=records)
a.output.write_text(json.dumps(report, indent=2) + '\n')
if any(x['returncode'] for x in records) or len(records) != 2:
    raise SystemExit(1)
expected = '[propext, Classical.choice, Quot.sound]'
lines = [line for line in records[1]['stdout'].splitlines() if 'depends on axioms:' in line]
if len(lines) != 3 or any(not line.endswith(expected) for line in lines):
    raise SystemExit('Unexpected theorem axiom dependencies; inspect the output')
work.cleanup()
print('Standalone kernel estimate and axiom report checked successfully.')
