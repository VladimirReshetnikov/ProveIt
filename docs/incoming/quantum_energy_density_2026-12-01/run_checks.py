#!/usr/bin/env python3
"""Reproduce finite checks; does not implement the assumed fast #SAT engine."""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exact-only', action='store_true',
                        help='Run the standard-library CNF and formal-word checks only')
    args = parser.parse_args()
    (ROOT / 'results').mkdir(exist_ok=True)
    commands = [
        ['code/gaussian_tensor_cnf.py', '--test', '--report', 'results/cnf_test_report.json',
         '--demo-dir', 'examples/dimacs_demo'],
        ['code/verify_rational_compositions.py', '--output', 'results/rational_composition_checks.json'],
    ]
    if not args.exact_only:
        commands += [
            ['code/validate_trotter.py', '--output', 'results/trotter_validation.json'],
            ['code/validate_higher_order.py', '--output', 'results/higher_order_validation.json',
             '--plot', 'figures/higher_order_scaling.pdf'],
        ]
    records = []
    for command in commands:
        start = time.monotonic()
        print('Running ' + command[0], flush=True)
        result = subprocess.run([sys.executable, *command], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, flush=True)
        records.append({'script': command[0], 'status': 'PASS' if result.returncode == 0 else 'FAIL',
                        'seconds': round(time.monotonic() - start, 3),
                        'returncode': result.returncode})
        if result.returncode:
            raise SystemExit(result.returncode)
    report = {'status': 'PASS', 'exact_only': args.exact_only,
              'python': sys.version, 'checks': records,
              'scope': 'Finite exact/numerical verification only; no upstream fast engine or Lean proof.'}
    (ROOT / 'results/reproduction_report.json').write_text(json.dumps(report, indent=2) + '\n')
    print('All selected checks passed.')


if __name__ == '__main__':
    main()
