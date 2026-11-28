#!/usr/bin/env python3
"""Verify the proposal inventory and the four primary source blobs."""
import csv
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = 'Analysis/GeneralizedRiemannHypothesis'
CORE = ('LatticesOfCorank', 'SiegelLemma', 'Discriminants', 'Count')

def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args], text=True).strip()

def main():
    if len(sys.argv) != 2:
        raise SystemExit('Usage: python3 verify_snapshots.py /path/to/ProveIt')
    repo = Path(sys.argv[1])
    with (HERE/'proposal_snapshots.tsv').open() as f:
        snapshots = list(csv.DictReader(f, delimiter='\t'))
    with (HERE/'proposal_comparison.tsv').open() as f:
        topics = list(csv.DictReader(f, delimiter='\t'))
    previous = {}
    for snap in snapshots:
        rev = snap['revision']
        tree = f'{rev}:{BASE}/docs/proposals'
        names = git(repo, 'ls-tree', '-r', '--name-only', tree).splitlines()
        dirs = {path.split('/')[0] for path in names}
        expected = {t['directory'] for t in topics if int(t[rev[:8]])}
        assert dirs == expected and len(dirs) == int(snap['directories'])
        for suffix, col in [('.md', 'Markdown files'), ('.tex', 'TeX files')]:
            assert sum(p.endswith(suffix) for p in names) == int(snap[col])
        print(f'{rev}   {len(dirs)} directories   {snap["combined"]} TeX/Markdown files')
        for mod in CORE:
            path = f'{BASE}/Lean/grh/src/New/Spanning/RemainingTerms/{mod}.lean'
            blob = git(repo, 'rev-parse', f'{rev}:{path}')
            assert previous.setdefault(mod, blob) == blob
    print(f'{len(topics)} distinct proposal directories across the audited snapshots.')
    for mod, blob in previous.items():
        print(f'{mod}.lean   {blob} (identical at all {len(snapshots)} revisions)')

if __name__ == '__main__':
    main()
