#!/usr/bin/env python3
"""Run the finite reference checks or rebuild the included Lean derivations."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run(script, *arguments, env):
    path = ROOT / script
    print(f'\nRunning {script}', flush=True)
    subprocess.run([sys.executable, str(path), *map(str, arguments)], cwd=path.parent,
                   check=True, env=env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--standalone', action='store_true', help='rebuild the two self-contained Lean supplements')
    parser.add_argument('--lean', help='path to the Lean 4.32.0 executable for the standalone supplements')
    parser.add_argument('--checkout', type=Path, help='also verify the Git pins and the Lake project replays against this ProveIt checkout')
    parser.add_argument('--lake', default='lake', help='Lake 4.32.0 executable for the project replays')
    args = parser.parse_args()
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    if args.lean:
        env['LEAN'] = str(Path(args.lean).resolve())
    if sys.flags.optimize or env.get('PYTHONOPTIMIZE'):
        raise SystemExit('Run with Python assertions enabled.')
    run('arithmetic_art/higher_budget.py', '--verify', ROOT/'arithmetic_art/budget_examples.json', env=env)
    run('arithmetic_art/higher_budget.py', env=env)
    for script in ('disks/nested.py', 'analytic_art/test_haar_coeff.py',
                   'spectral_art/local_rows.py', 'checks/height_profiles.py',
                   'c2_rational/check.py'):
        run(script, env=env)
    if args.standalone or args.lean or args.checkout:
        run('iteration_art/replay.py', env=env)
        run('bit_art/replay.py', env=env)
    if args.checkout:
        checkout = args.checkout.resolve()
        run('provenance/check_sources.py', checkout, env=env)
        run('source_audit/solution_scan.py', checkout, env=env)
        run('arithmetic_art/replay.py', checkout, '--lake', args.lake, env=env)
        run('higher_art/replay.py', checkout, '--lake', args.lake, env=env)
        run('spectral_art/replay.py', checkout, '--lake', args.lake, env=env)
    print('\nAll requested checks passed.', flush=True)


if __name__ == '__main__':
    main()
