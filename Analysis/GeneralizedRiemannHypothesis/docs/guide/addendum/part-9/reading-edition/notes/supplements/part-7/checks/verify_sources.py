"""Verify the audit's file identities and explicit source ranges on an unedited checkout."""
import argparse
import hashlib
import re
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
MACROS = {
    'lean': ('lean', 'src/', '.lean'),
    'causrc': ('lean', 'src/', '.lean'),
    'guide': ('guide', 'chapters/', '.tex'),
    'partref': ('guide', 'addendum/part-6/sections/', '.tex'),
}
RANGED = re.compile(r'\\(lean|causrc|guide|partref)\{([^{}]+)\}\{(\d+)\}\{(\d+)\}')
LOWER = re.compile(r'\\cauguide\{(\d+)\}\{(\d+)\}')
SINGLE = re.compile(r'\\arref\{(Lean/grh|docs/guide)/([^{}]+)\}\{(\d+)\}')


def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def verify_tree(manifest, folder):
    count = 0
    for line in manifest.read_text().splitlines():
        blob, path = line.split('\t', 1)
        if git_blob((folder / path).read_bytes()) != blob:
            raise ValueError(f'Git blob differs: {path}')
        count += 1
    return count


def ranges():
    for source in sorted((HERE / 'sections').glob('*.tex')):
        for lineno, line in enumerate(source.read_text().splitlines(), 1):
            prefix = (source.name, str(lineno))
            for macro, name, lo, hi in RANGED.findall(line):
                area, dirname, suffix = MACROS[macro]
                yield (*prefix, area, dirname + name + suffix, int(lo), int(hi))
            for lo, hi in LOWER.findall(line):
                yield (*prefix, 'guide', 'chapters/lower.tex', int(lo), int(hi))
            for area, name, lo in SINGLE.findall(line):
                yield (*prefix, 'guide' if area == 'docs/guide' else 'lean', name, int(lo), int(lo))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('guide', type=Path)
    parser.add_argument('grh', type=Path)
    parser.add_argument('--write-ranges', action='store_true', help='Regenerate the range manifest.')
    args = parser.parse_args()
    roots = {'guide': args.guide, 'lean': args.grh}
    for name, folder in roots.items():
        n = verify_tree(HERE / 'evidence' / (name + '-blobs.tsv'), folder)
        print(f'{name}: {n} manifest entries match Git blob identities.')
    lines = ['section\treport_line\ttree\tpath\tfirst\tlast\tgit_blob\trange_sha256']
    for section, line, area, path, first, last in ranges():
        data = (roots[area] / path).read_bytes()
        parts = data.splitlines(keepends=True)
        if not 1 <= first <= last <= len(parts):
            raise ValueError(f'{section}:{line} cites {path} {first}-{last}, file ends at {len(parts)}')
        selected = b''.join(parts[first-1:last])
        lines.append('\t'.join(map(str, (section, line, area, path, first, last,
                                        git_blob(data), hashlib.sha256(selected).hexdigest()))))
    out = HERE / 'evidence' / 'source-ranges.tsv'
    rendered = '\n'.join(lines) + '\n'
    if args.write_ranges:
        out.write_text(rendered)
    if out.read_text() != rendered:
        raise ValueError('Citation content or location differs from the archived range manifest.')
    print(f'{len(lines)-1} report citations match their source lines and SHA-256 digests.')


if __name__ == '__main__':
    main()
