"""Rebuild the unchanged ProveIt endpoint in its pinned root Lake project.

Usage: python3 integration/replay.py /path/to/ProveIt [--lake /path/to/lake]
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / 'pins.json').read_text())


def run(cwd, args):
    proc = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise SystemExit(proc.stdout)
    return proc.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('--lake', default='lake')
    args = parser.parse_args()
    root = args.root.resolve()
    if run(root, ['git', 'rev-parse', 'HEAD']) != PINS['commit']:
        raise SystemExit('Wrong ProveIt revision.')
    for name, digest in PINS['git_blobs'].items():
        data = (root / name).read_bytes()
        if hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() != digest:
            raise SystemExit('Unexpected input bytes: ' + name)
    print('ProveIt', PINS['commit'], flush=True)
    print(len(PINS['git_blobs']), 'project blob identities including adapter, imports and configuration', flush=True)
    print(run(root, [args.lake, '--version']), flush=True)
    print(run(root, [args.lake, 'env', 'lean', '--version']), flush=True)
    result = run(root, [args.lake, 'build', *(t + ':olean' for t in PINS['targets'])])
    for line in result.splitlines():
        if any(t in line for t in PINS['targets']) or 'Build completed' in line:
            print(line)
    # Confirm the locked external Git revisions after Lake has materialized the packages.
    for pkg, commit in PINS['packages'].items():
        if run(root / '.lake' / 'packages' / pkg, ['git', 'rev-parse', 'HEAD']) != commit:
            raise SystemExit('Wrong dependency revision: ' + pkg)
    print(len(PINS['packages']), 'external Lake package Git revisions verified', flush=True)
    with tempfile.TemporaryDirectory(prefix='grh-root-adapter-') as tmp:
        adapter = run(root, [args.lake, 'env', 'lean', '-o', str(Path(tmp) / 'GRHEndpointAdapter.olean'),
                             PINS['adapter']])
        if not (Path(tmp) / 'GRHEndpointAdapter.olean').is_file():
            raise SystemExit('Missing adapter object file.')
    print(adapter)
    matches = re.findall(r"'GRHPort\.classicalPRA_to_iPRA' depends on axioms: \[([^\]]*)\]", adapter)
    if len(matches) != 1 or set(matches[0].split(', ')) != {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit('Unexpected adapter audit.')
    print('Original root-project adapter: PASS')
    # Use precisely the same native proof body, with the project root import
    # that defines the calculus and all required elementary arithmetic lemmas.
    body = (HERE.parent / 'finite' / 'ObjectCut.lean').read_text()
    header = 'import ClosedAdapter\n'
    if not body.startswith(header):
        raise SystemExit('Unexpected finite/ObjectCut.lean header.')
    with tempfile.TemporaryDirectory(prefix='grh-root-cut-') as tmpdir:
        tmp = Path(tmpdir)
        cut = tmp / 'RootDiskCut.lean'
        cut.write_text('import IPRADerivations.Core.Order\n' + body[len(header):])
        report = run(root, [args.lake, 'env', 'lean', '--root=' + str(tmp),
                            '-o', str(tmp / 'RootDiskCut.olean'), str(cut)])
        if not (tmp / 'RootDiskCut.olean').is_file():
            raise SystemExit('Missing native cut object file.')
    audits = dict(re.findall(r"'DiskCut\.(\w+)' depends on axioms: \[([^\]]*)\]", report))
    print(report)
    expected = {'cutSelect', 'cutGlue', 'cellVariation'}
    if set(audits) != expected or any(set(s.split(', ')) != {'propext', 'Classical.choice', 'Quot.sound'} for s in audits.values()):
        raise SystemExit('Unexpected native cut audits.')
    print('Native cut proof bodies checked against the original calculus: PASS')


if __name__ == '__main__':
    main()
