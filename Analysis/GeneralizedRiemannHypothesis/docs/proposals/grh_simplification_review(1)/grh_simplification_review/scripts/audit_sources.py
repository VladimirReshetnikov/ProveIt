#!/usr/bin/env python3
"""Inventory the pinned source; optionally verify all source hashes from this review."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

PIN = 'cb598e155abe988e665222b7865f30f2c10bebef'
BASE = Path('Analysis/GeneralizedRiemannHypothesis/Lean/grh')


def inventory(repo):
    commit = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
    if commit != PIN:
        raise SystemExit('Wrong snapshot: expected ' + PIN + ', got ' + commit)
    root = repo / BASE / 'src'
    files = {'.'.join(p.relative_to(root).with_suffix('').parts): p
             for p in root.rglob('*.lean')}
    imports = {m: [name for line in p.read_text().splitlines()
                   if line.startswith('import ') for name in line.split()[1:]
                   if name in files] for m, p in files.items()}
    reached = set()
    def visit(m):
        if m in reached:
            return
        reached.add(m)
        for dep in imports[m]:
            visit(dep)
    visit('Main')
    records = {}
    for m, p in sorted(files.items()):
        data = p.read_bytes()
        records[str(p.relative_to(repo))] = {
            'sha256': hashlib.sha256(data).hexdigest(),
            'bytes': len(data), 'physical_lines': len(data.splitlines()),
            'in_Main_import_closure': m in reached
        }
    return {'commit': commit, 'method': 'Physical lines, including blank lines and comments; direct import graph, not declaration dependency graph.',
            'files': len(files), 'physical_lines': sum(r['physical_lines'] for r in records.values()),
            'Main_import_closure_files': len(reached),
            'outside_Main': [m for m in sorted(files) if m not in reached],
            'outside_Main_physical_lines': sum(len(files[m].read_bytes().splitlines()) for m in files if m not in reached),
            'sources': records}


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('repository', type=Path)
    ap.add_argument('--write', type=Path)
    ap.add_argument('--verify', type=Path)
    args = ap.parse_args()
    result = inventory(args.repository)
    if args.verify:
        expected = json.loads(args.verify.read_text())
        assert result == expected, 'Snapshot or source hash mismatch'
    if args.write:
        args.write.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k:v for k,v in result.items() if k != 'sources'}, indent=2))
