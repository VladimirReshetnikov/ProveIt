#!/usr/bin/env python3
"""Reproduce source counts and consumer searches at the audited ProveIt pin.

This is a lexical source audit, not a Lean dependency or soundness checker.
"""
import argparse
import hashlib
import json
import re
import subprocess
from collections import deque
from pathlib import Path

PIN = '42fef19fc350f962f2764d4f969997453437fe61'
BASE = Path('Analysis/GeneralizedRiemannHypothesis/Lean/grh')

def strip_comments(text):
    out = []; i = 0; depth = 0; string = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i): depth += 1; out.extend('  '); i += 2
            elif text.startswith('-/', i): depth -= 1; out.extend('  '); i += 2
            else: out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif string:
            out.append(text[i])
            if text[i] == '\\' and i + 1 < len(text):
                out.append(text[i+1]); i += 2; continue
            if text[i] == '"': string = False
            i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0: j = len(text)
            out.extend(' ' * (j-i)); i = j
        elif text.startswith('/-', i): depth = 1; out.extend('  '); i += 2
        else:
            string = text[i] == '"'; out.append(text[i]); i += 1
    return ''.join(out)

def shortest_path(graph, start, target):
    todo = deque([(start, [start])]); seen = {start}
    while todo:
        node, path = todo.popleft()
        if node == target: return path
        for nxt in graph.get(node, []):
            if nxt not in seen: seen.add(nxt); todo.append((nxt, path+[nxt]))
    return None

def audit(repo):
    pin = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
    if pin != PIN: raise SystemExit(f'Expected {PIN}; found {pin}')
    root = repo / BASE / 'src'
    files = sorted(root.rglob('*.lean'))
    manifest = []; graph = {}; texts = {}
    for p in files:
        text = p.read_text(); clean = strip_comments(text)
        module = '.'.join(p.relative_to(root).with_suffix('').parts)
        graph[module] = re.findall(r'^import\s+(\S+)', clean, re.M)
        texts[p.relative_to(root).as_posix()] = clean
        manifest.append({'path': p.relative_to(root).as_posix(),
                         'sha256': hashlib.sha256(p.read_bytes()).hexdigest(),
                         'physical_lines': len(text.splitlines()),
                         'active_lines': sum(bool(s.strip()) for s in clean.splitlines())})
    target = 'Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean'
    selected = []
    # Inclusive physical ranges at this immutable pin; overlaps are never summed.
    regions = [
        ('commutator symbol and cocycle calculation', 389, 441),
        ('one local telescope', 493, 534),
        ('conjugated local telescope', 536, 593),
        ('Jacobi root and distribution adapters', 628, 697),
        ('global cocycle, normalization, ramification', 758, 858),
        ('finite-singular specialization and wrapper', 862, 956),
        ('public constructor', 960, 1035),
    ]
    raw = (root / target).read_text().splitlines()
    clean = texts[target].splitlines()
    for label, first, last in regions:
        selected.append({'label': label, 'first_line': first, 'last_line': last,
                         'physical_lines': len(raw[first-1:last]),
                         'active_lines': sum(bool(s.strip()) for s in clean[first-1:last])})
    tokens = ['exists_isKolyvaginSystem', 'exists_detecting_points_component',
              'exists_length_shaOdd_le']
    occurrences = {}
    for token in tokens:
        occurrences[token] = [
            {'path': path, 'line': i, 'source': line.strip()}
            for path, text in texts.items()
            for i, line in enumerate(text.splitlines(), 1)
            if re.search(r'(?<![A-Za-z0-9_])' + re.escape(token) + r'(?![A-Za-z0-9_])', line)
        ]
    return {'repository': 'VladimirReshetnikov/ProveIt', 'commit': pin,
            'count_method': 'Physical lines and nonblank lines after nested Lean comments are removed. Strings are preserved. Counts are lexical, not declaration dependencies.',
            'src_file_count': len(manifest),
            'src_physical_lines': sum(f['physical_lines'] for f in manifest),
            'src_active_lines': sum(f['active_lines'] for f in manifest),
            'target_regions': selected, 'occurrences': occurrences,
            'import_path_to_target': shortest_path(graph, 'Main', target[:-5].replace('/', '.')),
            'files': manifest}

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    result = audit(args.repository)
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k:v for k,v in result.items() if k != 'files'}, indent=2))
