#!/usr/bin/env python3
"""Run all exact verification suites and save their complete output."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
results = root / 'results'
results.mkdir(exist_ok=True)
programs = ['test_persistent_memory.py', 'test_patchfold.py', 'verify_tree_identity.py']
records = []
with (results / 'reproduction.log').open('w', encoding='utf-8') as log:
    for name in programs:
        completed = subprocess.run([sys.executable, str(root / 'code' / name)],
                                   cwd=root, text=True, capture_output=True)
        log.write(f'PROGRAM: {name}\n')
        log.write(completed.stdout)
        log.write(completed.stderr)
        log.write(f'EXIT: {completed.returncode}\n\n')
        records.append({'program': name, 'returncode': completed.returncode})
        print(f'{name}: ' + ('PASS' if completed.returncode == 0 else 'FAIL'), flush=True)
        if completed.returncode:
            print(completed.stdout, completed.stderr, file=sys.stderr)
            raise SystemExit(completed.returncode)
summary = {
    'python_version': sys.version.split()[0],
    'all_passed': True,
    'suites': records,
    'scope': 'Exact finite verification of memory compiler, complete path specialization, and tree contraction semantics; full worst-case top-tree adapter is not implemented.'
}
(results / 'reproduction.json').write_text(json.dumps(summary, indent=2) + '\n')
print('All exact suites passed. Complete log: results/reproduction.log')
