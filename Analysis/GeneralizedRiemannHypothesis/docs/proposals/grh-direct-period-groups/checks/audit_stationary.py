"""Audit the stationary-position interface and proposal inventory in a ProveIt checkout.
Run: python3 audit_stationary.py /path/to/ProveIt
"""
import argparse
import json
from pathlib import Path
import re
import subprocess

PIN = '6e1b236f34f7840c014fac93343746acfa69223b'
PROJECT = Path('Analysis/GeneralizedRiemannHypothesis')


def git(root, *args):
    return subprocess.check_output(['git', '-C', str(root), *args], text=True).strip()


def strip_lean_comments(text):
    # Preserve physical line numbers. Double quotes can contain delimiter-like text.
    depth = 0
    quote = False
    pos = 0
    out = []
    while pos < len(text):
        c = text[pos]
        tok = text[pos:pos+2]
        if depth:
            if tok == '/-':
                depth += 1
                pos += 2
            elif tok == '-/':
                depth -= 1
                pos += 2
            else:
                out.append('\n' if c == '\n' else ' ')
                pos += 1
        elif quote:
            if c == '\\' and pos+1 < len(text):
                out.append(text[pos:pos+2])
                pos += 2
            else:
                out.append(c)
                quote = c != '"'
                pos += 1
        elif tok == '/-':
            depth = 1
            pos += 2
        elif tok == '--':
            eol = text.find('\n', pos)
            pos = len(text) if eol < 0 else eol
        else:
            out.append(c)
            quote = c == '"'
            pos += 1
    return ''.join(out)


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('checkout', type=Path)
    root = arg.parse_args().checkout
    prefix = root / PROJECT
    src = prefix / 'Lean/grh/src'
    relative_target = Path('New/Appendix/DiscreteSeries/StationaryPosition.lean')
    target = src / relative_target
    revision = git(root, 'rev-parse', 'HEAD')
    if revision != PIN:
        raise ValueError('Use the pinned checkout '+PIN)
    code = strip_lean_comments(target.read_text())
    lines = code.splitlines()
    original = target.read_text().splitlines()
    regions = [(1, 41), (42, 268), (269, 383), (384, 501),
               (502, 696), (697, len(original))]
    counts = [{'first': a, 'last': b,
               'nonblank_noncomment': sum(bool(s.strip()) for s in lines[a-1:b])}
              for a, b in regions]
    consumers = []
    concrete = re.compile(r'\b(AreOppositeNodes|AreSeparatedNodes|polyVec|positionVec|positionIsometry|isometryScale|alternatingSignForm)\b')
    witness_refs = []
    for file in sorted(src.rglob('*.lean')):
        if file == target:
            continue
        other = strip_lean_comments(file.read_text())
        for n, line in enumerate(other.splitlines(), 1):
            if re.search(r'\bexists_isStationary\b', line):
                consumers.append([str(file.relative_to(src)), n, line.strip()])
            if concrete.search(line):
                witness_refs.append([str(file.relative_to(src)), n, line.strip()])
    proposals = prefix / 'docs/proposals'
    summaries = []
    target_terms = re.compile(r'StationaryPosition|exists.isStationary|stationary\s+positions?|Krylov|Loewner|Löwner', re.I)
    neighbour_terms = re.compile(r'MinorSecondOrder|\bVandermonde\b|\bresolvent\b', re.I)
    for directory in sorted(proposals.iterdir()):
        if not directory.is_dir():
            continue
        tex = sorted(directory.rglob('*.tex'))
        hits, neighbours = [], []
        for file in tex:
            for n, line in enumerate(file.read_text(errors='replace').splitlines(), 1):
                for regex, results in [(target_terms, hits), (neighbour_terms, neighbours)]:
                    found = regex.findall(line)
                    if found:
                        results.append([str(file.relative_to(proposals)), n, found])
        summaries.append({'directory':directory.name,'tex_files':len(tex),
                          'target_hits':hits,'nearby_terminology':neighbours})
    report = {'commit':revision,'target':str(relative_target),
              'physical_lines':len(original),
              'nonblank_noncomment':sum(bool(s.strip()) for s in lines),
              'regions':counts,'consumers':consumers,'external_concrete_witness_refs':witness_refs,
              'proposal_count':len(summaries),'total_tex_files':sum(x['tex_files'] for x in summaries),
              'proposal_scan':summaries}
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
