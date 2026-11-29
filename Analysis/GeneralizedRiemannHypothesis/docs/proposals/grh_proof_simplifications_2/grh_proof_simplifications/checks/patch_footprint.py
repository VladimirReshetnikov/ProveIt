"""Apply the complete candidate to temporary copies and count the changed Lean code."""
import argparse
import subprocess
import tempfile
from pathlib import Path
from shutil import copyfile

from check_shells import code_lines


def counts(path):
    if not path.exists():
        return 0, 0
    lines = path.read_text().splitlines()
    return len(lines), sum(code_lines(lines))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    args = parser.parse_args()
    archive = Path(__file__).resolve().parents[1]
    patch = archive / 'integration/weighted-shells.patch'
    base = Path('Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/Spanning/Frames')
    names = ['Shells', 'FiniteShells', 'RealShells', 'WeightedShells']
    totals = [0, 0]
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / base).mkdir(parents=True)
        for name in names[:-1]:
            filename = base / f'{name}.lean'
            copyfile(args.checkout / filename, tmp / filename)
        subprocess.run(['git', 'apply', str(patch)], check=True, cwd=tmp)
        expected = (archive / 'verification/WeightedShells.lean').read_bytes()
        assert (tmp / base / 'WeightedShells.lean').read_bytes() == expected
        print('module            physical old/new     code old/new')
        for name in names:
            filename = base / f'{name}.lean'
            old, new = counts(args.checkout / filename), counts(tmp / filename)
            print(f'{name:<16} {old[0]:4} / {new[0]:4}       {old[1]:4} / {new[1]:4}')
            for j in range(2):
                totals[j] += new[j] - old[j]
    print(f'Net change: {totals[0]} physical lines, {totals[1]} nonblank noncomment lines')


if __name__ == '__main__':
    main()
