#!/usr/bin/env python3
"""Audit the proposed local quadric replacement using a ProveIt checkout.

Usage: python3 audit_imports.py /path/to/ProveIt > import-audit.json
Reads the working tree. Results are static and do not certify elaboration.
"""
import argparse
import hashlib
import json
import re
import subprocess
from collections import defaultdict, deque
from pathlib import Path

PREFIX = 'Lib.SiegelWeil.OneVector.'
RECEIVER = PREFIX + 'StandardQuadrics'
TARGETS = [PREFIX + name for name in ['ResidueClasses', 'ClassGaussSums', 'SemilocalDensityBounds']]
REPLACEMENT = PREFIX + 'FinitePlaceDensity'
SCOPE = 'New.Floors.IntegralPlace'
IMPORT = re.compile(r'^\s*(?:(?:public|meta)\s+)*import\s+([^\n]+)', re.M)
DECL = re.compile(r'^(?:noncomputable\s+)?(?:def|theorem|lemma)\s+([\w\u2080-\u2089]+)', re.M)
TOKENS = re.compile(r'/-|--|"')
BLOCK = re.compile(r'/-|-/')
STRING = re.compile(r'\\(?:.|\n)|"')
ATTRS = re.compile(r'^\s*(?:@\[|attribute\b|instance\b|(?:scoped|local)\s+(?:instance|notation)|'
                   r'(?:syntax|macro|notation|export|elab|initialize|alias|class|structure|'
                   r'infix[rl]?|prefix|postfix)\b)', re.M)


def command(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def source_code(text):
    """Preserve line numbers while ignoring nested Lean comments and ordinary strings."""
    pieces = []
    start = 0
    while match := TOKENS.search(text, start):
        pieces.append(text[start:match.start()])
        token = match.group()
        if token == '--':
            stop = text.find('\n', match.end())
            stop = len(text) if stop < 0 else stop
        elif token == '"':
            stop = match.end()
            while delimiter := STRING.search(text, stop):
                stop = delimiter.end()
                if delimiter.group() == '"':
                    break
            else:
                raise ValueError('Unterminated quoted string')
        else:
            depth = 1
            stop = match.end()
            while depth:
                delimiter = BLOCK.search(text, stop)
                if not delimiter:
                    raise ValueError('Unterminated comment')
                depth += 1 if delimiter.group() == '/-' else -1
                stop = delimiter.end()
        pieces.append(' ' + '\n' * text.count('\n', match.start(), stop) + ' ')
        start = stop
    pieces.append(text[start:])
    return ''.join(pieces)


def reachable(graph, origin):
    seen = set()
    queue = [origin]
    while queue:
        name = queue.pop()
        if name not in seen:
            seen.add(name)
            queue.extend(graph[name] - seen)
    return seen


def shortest_path(graph, origin, destination):
    previous = {origin: None}
    queue = deque([origin])
    while queue:
        current = queue.popleft()
        if current == destination:
            path = []
            while current is not None:
                path.append(current)
                current = previous[current]
            return list(reversed(path))
        for name in sorted(graph[current]):
            if name not in previous:
                previous[name] = current
                queue.append(name)
    raise ValueError(f'No path from {origin} to {destination}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    args = parser.parse_args()
    root = args.checkout.resolve()
    base = root / 'Analysis/GeneralizedRiemannHypothesis'
    src = base / 'Lean/grh/src'
    paths = {'.'.join(p.relative_to(src).with_suffix('').parts): p for p in src.rglob('*.lean')}
    content = {k: source_code(p.read_text()) for k, p in paths.items()}
    imports = {k: {m for s in IMPORT.findall(body) for m in s.split() if m in paths}
               for k, body in content.items()}
    dependents = defaultdict(set)
    for k, values in imports.items():
        for v in values:
            dependents[v].add(k)
    main_scope = reachable(imports, 'Main')
    edited = dict(imports)
    assert TARGETS[-1] in imports[RECEIVER]
    edited[RECEIVER] = (imports[RECEIVER] - {TARGETS[-1]}) | {REPLACEMENT}
    edited_scope = reachable(edited, 'Main')
    assert main_scope - edited_scope == set(TARGETS) and not edited_scope - main_scope
    records = {}
    names = {}
    for mod in TARGETS:
        code = content[mod]
        assert re.findall(r'^namespace\s+([^\s]+)', code, re.M) == [SCOPE]
        assert not ATTRS.findall(code), f'Automation/notation source requires fresh review: {mod}'
        source = paths[mod].read_text()
        new_names = list(DECL.finditer(code))
        for i, match in enumerate(new_names):
            name = match.group(1)
            start = code.count('\n', 0, match.start()) + 1
            boundary = new_names[i + 1].start() if i + 1 < len(new_names) else len(code)
            sublines = code[match.start():boundary].splitlines()
            while sublines and (not sublines[-1].strip() or
                                re.match(r'^(?:end|open|variable|omit|include|section)\b',
                                         sublines[-1].strip())):
                sublines.pop()
            names[name] = {'module': mod, 'first_line': start, 'last_line': start + len(sublines) - 1,
                           'other_module_hits': []}
        records[mod] = {'lines': len(source.splitlines()), 'nonblank_code_lines':
                        sum(bool(s.strip()) for s in code.splitlines()), 'declarations': len(new_names),
                        'sha256': hashlib.sha256(source.encode()).hexdigest(),
                        'direct_importers': sorted(dependents[mod]),
                        'automation_or_notation_registrations_found': []}
    assert len(names) == 25
    can_import = {m: reachable(dependents, m) for m in TARGETS}
    lookup = re.compile(r'(?<![\w\'])(' + '|'.join(map(re.escape, names)) + r')(?![\w\'])')
    for mod, code in sorted(content.items()):
        if mod in TARGETS:
            continue
        for ln, line in enumerate(code.splitlines(), 1):
            for match in lookup.finditer(line):
                name = match.group()
                home = names[name]['module']
                if mod not in can_import[home]:
                    verdict = 'unavailable here by import graph; different declaration'
                elif mod == RECEIVER:
                    verdict = 'live reference in tail to be replaced'
                    assert ln >= 166
                else:
                    raise ValueError(f'Unexpected potentially live use: {mod}:{ln}: {name}')
                names[name]['other_module_hits'].append({
                    'module': mod, 'line': ln, 'classification': verdict, 'line_text': line.strip()})
    linked = [name for name, obj in names.items()
              if any(hit['module'] == RECEIVER for hit in obj['other_module_hits'])]
    assert set(linked) == {'mem_latticeMultiple', 'residueClass', 'volume_residueClass',
                           'measure_residueClass_le_idealZeta'}
    files = [m for m in main_scope if m in TARGETS]
    report = {
        'source_commit': command(['git', 'rev-parse', 'HEAD'], root),
        'proof_root': 'Main',
        'scope': 'All project-local modules in Lean/grh/src. Mathlib and the external toolchain are excluded.',
        'limits': 'Static import closure and identifier-use scan only. An integrated build is required for '
                  'theorem search, elaboration, attribute and proof-size confirmation.',
        'counterfactual': {RECEIVER: {'replace_import': TARGETS[-1], 'with': REPLACEMENT}},
        'proof_import_modules_before': len(main_scope), 'proof_import_modules_after_edge_edit': len(edited_scope),
        'lost_modules': sorted(files), 'lost_physical_lines': sum(records[m]['lines'] for m in files),
        'lost_nonblank_code_lines': sum(records[m]['nonblank_code_lines'] for m in files),
        'shortest_import_path_root_to_consumer': shortest_path(imports, 'Main',RECEIVER),
        'target_modules': records, 'target_declarations': names,
        'receiver_references': sorted(linked),
    }
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
