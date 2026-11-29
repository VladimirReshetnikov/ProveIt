#!/usr/bin/env python3
"""Check the three component files in an existing pinned Mathlib checkout."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import sys

MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'
FILES = ['FiniteFrameNorm.lean', 'FiniteValuationAuerbach.lean', 'PrefixHeightMoments.lean']


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--mathlib', required=True, type=Path)
    ap.add_argument('--lake', default='lake')
    args = ap.parse_args()
    root = Path(__file__).resolve().parents[1]
    checkout = args.mathlib.resolve()
    rev = subprocess.run(['git', '-C', str(checkout), 'rev-parse', 'HEAD'],
                         capture_output=True, text=True, check=True).stdout.strip()
    if rev != MATHLIB:
        raise SystemExit(f'Expected Mathlib {MATHLIB}, found {rev}')
    env = os.environ.copy()
    lake = Path(args.lake)
    if lake.is_absolute():
        env['PATH'] = str(lake.parent) + os.pathsep + env.get('PATH', '')
    version = subprocess.run([args.lake, 'env', 'lean', '--version'], cwd=checkout,
                             env=env, capture_output=True, text=True, check=True).stdout.strip()
    results = []
    for name in FILES:
        path = root / 'lean' / name
        proc = subprocess.run([args.lake, 'env', 'lean', str(path)], cwd=checkout,
                              env=env, capture_output=True, text=True)
        output = proc.stdout + proc.stderr
        (root / 'evidence' / (name + '.check.log')).write_text(output)
        result = dict(file='lean/'+name, sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                      exit_code=proc.returncode, sorryAx_in_output='sorryAx' in output,
                      output=output)
        results.append(result)
        print(f'{name}: exit {proc.returncode}', flush=True)
    summary = dict(lean=version, mathlib_commit=rev, checked_components=results,
                   full_grh_build=False, source_adapters_compiled=False,
                   scope='Generic component checks only, using existing compiled Mathlib dependencies.')
    (root / 'evidence' / 'lean_verification.json').write_text(json.dumps(summary, indent=2)+'\n')
    good = all(r['exit_code'] == 0 and not r['sorryAx_in_output'] for r in results)
    sys.exit(0 if good else 1)


if __name__ == '__main__':
    main()
