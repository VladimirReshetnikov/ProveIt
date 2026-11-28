"""Verify file identity, declaration anchors, and the complete active proposal census."""
import csv
import subprocess
import sys
from pathlib import Path

PIN = '62adcb6aa2235f0223b4dea50558c891835829f9'
BASE = 'Analysis/GeneralizedRiemannHypothesis'
SRC = f'{BASE}/Lean/grh/src'
ROOT = Path(__file__).resolve().parent
CHECKOUT = Path(sys.argv[1])


def git(*args):
    return subprocess.check_output(['git', '-C', str(CHECKOUT), *args], text=True)


if __name__ == '__main__':
    with (ROOT/'source_anchors.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    for row in rows:
        obj = f"{PIN}:{SRC}/{row['file']}"
        assert git('rev-parse', obj).strip() == row['git_blob']
        line = git('show', obj).splitlines()[int(row['line'])-1]
        assert row['anchor'] in line, (row, line)
    with (ROOT/'proposal_census.tsv').open() as f:
        proposals = list(csv.DictReader(f, delimiter='\t'))
    prefix = f'{BASE}/docs/proposals'
    active = {row['directory']: row['git_tree_sha1'] for row in proposals if row['status']=='active'}
    listing = git('ls-tree', f'{PIN}:{prefix}').splitlines()
    actual = {entry.split('\t')[1]:entry.split()[2] for entry in listing if entry.split()[1]=='tree'}
    assert actual == active
    print(f'{len(rows)} declaration and call anchors verified.')
    print(f'{len(active)} active proposal directory names and Git tree IDs verified at {PIN}.')
    print('Historical comparisons are identified separately in the census.')
