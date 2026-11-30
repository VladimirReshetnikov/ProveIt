"""Replay the new arithmetic checks. Use --lean for the version-pinned Lean files."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def run(args, cwd, env=None):
    print(' '.join(map(str, args)), flush=True)
    subprocess.run(args, cwd=cwd, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--lean-bin', default='lean')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    native = root / 'formal_artifacts'
    run([sys.executable, '-B', 'replay.py'], native)
    for program in sorted((root / 'code').glob('*.py')):
        run([sys.executable, '-B', program.name], program.parent)
    if args.lean:
        run([args.lean_bin, '--version'], native)
        run([args.lean_bin, 'PinnedPacket.lean'], native)
        with tempfile.TemporaryDirectory() as directory:
            env = os.environ.copy()
            env['LEAN_PATH'] = directory + os.pathsep + env.get('LEAN_PATH', '')
            run([args.lean_bin, '-o', Path(directory)/'ClosedAdapter.olean', 'ClosedAdapter.lean'], native)
            run([args.lean_bin, '-o', Path(directory)/'ObjectEndpoint.olean', 'ObjectEndpoint.lean'],native,env)
            run([args.lean_bin, '-o', Path(directory)/'PacketEndpoint.olean', 'PacketEndpoint.lean'], native, env)
            run([args.lean_bin, 'OptionalRoot.lean'], native, env)
    print('All requested checks passed.')


if __name__ == '__main__':
    main()
