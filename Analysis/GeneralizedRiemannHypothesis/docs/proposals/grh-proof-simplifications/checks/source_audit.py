"""Audit source-region sizes and proposal tree IDs in an existing ProveIt checkout."""
import argparse
from pathlib import Path
import subprocess

PIN = '42fef19fc350f962f2764d4f969997453437fe61'
BASE = 'Analysis/GeneralizedRiemannHypothesis'
REGIONS = {
    'Lib/ClassField/HeckeL/IdelicThetaSum': [(1, 447)],
    'Lib/ClassField/HeckeL/ContinuationAtOne': [(436, 809)],
    'New/UpperBound/ElementaryDivisors/FrobeniusFactors':
        [(269, 390), (520, 702), (736, 781), (793, 817)],
    'New/Congruences/Selmer/Line': [(291, 348), (387, 431)],
}


def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args], text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repo', type=Path)
    args = parser.parse_args()
    print('Source pin', PIN)
    print('PROPOSALS')
    print(git(args.repo, 'ls-tree', f'{PIN}:{BASE}/docs/proposals'), end='')
    print('CANDIDATE REGIONS (physical lines, including declarations, comments and whitespace)')
    for module, regions in REGIONS.items():
        item = f'{PIN}:{BASE}/Lean/grh/src/{module}.lean'
        sha = git(args.repo, 'rev-parse', item).strip()
        lines = git(args.repo, 'show', item).splitlines()
        print(module, sha, 'file length', len(lines))
        for first, last in regions:
            assert 1 <= first <= last <= len(lines)
            print(f'  {first}..{last} ({last-first+1} lines)')
    print('Source anchors in Selmer/Line are a subset of the logical replacement.')


if __name__ == '__main__':
    main()
