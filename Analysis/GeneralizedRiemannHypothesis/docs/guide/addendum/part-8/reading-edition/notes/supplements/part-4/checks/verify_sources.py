"""Verify source bytes, pinned citation ranges, and optionally a checkout's Git inventory."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha1
from pathlib import Path
import re
import subprocess

CHECKS = Path(__file__).resolve().parent
REPORT = CHECKS.parent
REVISION = '1801dbbd85a917c56fc31d484546e773fd6c8866'
SUBTREE = 'Analysis/GeneralizedRiemannHypothesis'
ROOTS = {'grh': 'Lean/grh', 'guide': 'docs/guide'}


def split_name(name):
    label, relative = name.split('/', 1)
    return label, relative


def groups(name):
    return name.split('/')[2] if name.startswith('guide/addendum/') else name.split('/')[0]


def git_inventory(checkout):
    base = f'{REVISION}:{SUBTREE}'
    raw = subprocess.check_output(['git', '-C', str(checkout), 'ls-tree', '-rz', base, '--', *ROOTS.values()])
    result = {}
    for entry in raw.split(b'\0'):
        if not entry:
            continue
        info, path = entry.decode().split('\t', 1)
        _, kind, digest = info.split()
        assert kind == 'blob', (kind, path)
        label = next(label for label, root in ROOTS.items() if path.startswith(root+'/'))
        result[label+path[len(ROOTS[label]):]] = digest
    return result


def citations():
    pattern = re.compile(r'\\(sLean|sGuide|aLean|aGuide)\{([^{}]+)\}\{(\d+)\}\{(\d+)\}')
    for p in sorted((REPORT/'sections').glob('*.tex')):
        data = p.read_text()
        for kind, name, start, stop in pattern.findall(data):
            if kind.endswith('Lean'):
                name = f'grh/src/{name}.lean'
            elif kind == 'sGuide':
                name = f'guide/chapters/{name}.tex'
            else:
                name = f'guide/{name}.tex'
            yield p.stem, name, int(start), int(stop)
        for part, name in re.findall(r'\\partfile\{(\d+)\}\{([^{}]+)\}',data):
            yield p.stem, f'guide/addendum/part-{part}/sections/{name}.tex', 1, 1
        for name in re.findall(r'\\ch\{([^{}]+)\}',data):
            yield p.stem, f'guide/chapters/{name}.tex', 1, 1


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path, help='Analysis/GeneralizedRiemannHypothesis or a staged directory with grh/ and guide/')
    parser.add_argument('--git', type=Path, help='optional repository containing the pinned Git objects')
    args = parser.parse_args()
    listed = dict(reversed(line.split('\t', 1)) for line in (CHECKS/'source-blobs.tsv').read_text().splitlines())
    assert len(listed) == 945
    if args.git:
        assert git_inventory(args.git) == listed, 'Pinned Git inventory differs'
        print('The two complete pinned Git subtrees match the manifest.')
    roots = {k: args.root/(v if (args.root/v).is_dir() else k) for k,v in ROOTS.items()}
    def source(name):
        label, relative = split_name(name)
        return roots[label]/relative
    for name, expected in listed.items():
        data = source(name).read_bytes()
        computed = sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()
        assert computed == expected, (name, expected, computed)
    print('Git blob bytes:', sorted(Counter(map(groups, listed)).items()), 'total', len(listed))
    references = list(citations())
    for section, name, first, last in references:
        assert name in listed, (section, name)
        count = len(source(name).read_text().splitlines())
        assert 1 <= first <= last <= count, (section, name, first, last, count)
    print(f'Checked {len(references)} source references, including chapter and addendum links.')
    print('Five exported statements; the blob and location checks do not elaborate Lean.')


if __name__ == '__main__':
    main()
