"""Check the source snapshot and all proposal-directory Git identities."""
import argparse
import csv
import subprocess
from pathlib import Path

PIN = 'f05a07be3bda29ddd100931fdb4bb28aeeaaa52b'
PREFIX = 'Analysis/GeneralizedRiemannHypothesis/'
TREES = {'Lean/grh': 'a7466ee10c193a310d4a3a040fa4a4db940616a3',
         'docs/guide': 'c438d520f3fcb6f812439267466e6aff1f27ae30',
         'docs/proposals': 'b18ff501f642802d186b1d62bc8ce74b19f3180c'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('checkout', type=Path)
    root = parser.parse_args().checkout
    def git(*args):
        return subprocess.check_output(['git', '-C', str(root), *args], text=True).strip()
    for path, expected in TREES.items():
        assert git('rev-parse', f'{PIN}:{PREFIX}{path}') == expected
    table = Path(__file__).resolve().parents[1] / 'audit' / 'proposal_census.tsv'
    with table.open() as stream:
        proposals = list(csv.DictReader(stream, delimiter='\t'))
    names = git('ls-tree', '--name-only', f'{PIN}:{PREFIX}docs/proposals').splitlines()
    assert names == [row['proposal'] for row in proposals]
    for row in proposals:
        path = f"{PREFIX}docs/proposals/{row['proposal']}"
        assert git('rev-parse', f'{PIN}:{path}') == row['git_tree']
        listing = git('ls-tree', '-r', '--name-only', f'{PIN}:{path}').splitlines()
        assert sum(x.endswith('.tex') for x in listing) == int(row['tex_files'])
    print(f"Verified 3 subtrees, {len(names)} proposal directories, "
          f"{sum(int(row['tex_files']) for row in proposals)} TeX sources against {PIN}.")


if __name__ == '__main__':
    main()
