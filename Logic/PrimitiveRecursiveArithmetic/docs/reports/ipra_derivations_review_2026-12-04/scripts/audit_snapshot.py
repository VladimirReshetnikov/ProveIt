#!/usr/bin/env python3
"""Reproduce the review's static source inventory; this is NOT a Lean build.

Usage: python3 audit_snapshot.py /path/to/ProveIt /path/to/evidence
The scanner removes nested Lean comments and string literals before counting
declaration starts, imports, and trust-sensitive tokens. Counts describe source
syntax, not independently checked declarations or completed source theorems.
"""
from __future__ import annotations
import argparse
import collections
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
from _snapshot import PIN, require_snapshot

REL = Path('Logic/PrimitiveRecursiveArithmetic/Derivations/Lean')

def git(root, *args):
    return subprocess.check_output(['git', '-C', str(root), *args], text=True).strip()

def scrub(text):
    """Keep newlines/offsets, blank comments (including nested) and strings."""
    out = list(text)
    i, n, depth, quoted = 0, len(text), 0, False
    while i < n:
        if depth:
            if text.startswith('/-', i):
                out[i:i+2] = '  '; depth += 1; i += 2
            elif text.startswith('-/', i):
                out[i:i+2] = '  '; depth -= 1; i += 2
            else:
                if text[i] != '\n': out[i] = ' '
                i += 1
        elif quoted:
            if text[i] == '\\' and i + 1 < n:
                out[i] = ' '; i += 1
                if text[i] != '\n': out[i] = ' '
                i += 1
            elif text[i] == '"':
                out[i] = ' '; quoted = False; i += 1
            else:
                if text[i] != '\n': out[i] = ' '
                i += 1
        elif text.startswith('/-', i):
            out[i:i+2] = '  '; depth = 1; i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0: j = n
            out[i:j] = ' ' * (j-i); i = j
        elif text[i] == '"':
            out[i] = ' '; quoted = True; i += 1
        else:
            i += 1
    return ''.join(out)

def dump_csv(path, rows, fields):
    with path.open('w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader(); w.writerows(rows)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('repository', type=Path)
    ap.add_argument('output', type=Path)
    args = ap.parse_args()
    root, out = require_snapshot(args.repository), args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    head = git(root, 'rev-parse', 'HEAD')
    tracked = git(root, 'ls-files', '-z', '--', REL.as_posix()).split('\0')
    files = sorted(root / name for name in tracked if name.endswith('.lean'))
    modules, rows, flags, decls = {}, [], [], []
    declaration = re.compile(r'^[ \t]*(?:(?:private|protected|noncomputable|unsafe|partial)[ \t]+)*(theorem|lemma|def|abbrev|structure|inductive|instance|axiom)\b(?:[ \t]+([^\s:(\[{]+))?', re.M)
    suspicious = re.compile(r'\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by|extern)\b')
    for f in files:
        raw = f.read_bytes(); text = raw.decode('utf-8'); clean = scrub(text)
        relative = f.relative_to(root).as_posix()
        module = '.'.join(f.relative_to(root / REL).with_suffix('').parts)
        imports = re.findall(r'^\s*import\s+([^\n]+)', clean, re.M)
        modules[module] = [w for line in imports for w in line.split()]
        ds = list(declaration.finditer(clean))
        for m in ds:
            decls.append(dict(path=relative, line=clean.count('\n', 0, m.start())+1,
                              kind=m.group(1), name=m.group(2) or '<anonymous>'))
        for m in suspicious.finditer(clean):
            flags.append(dict(path=relative, line=clean.count('\n', 0, m.start())+1,
                              token=m.group(0)))
        parts = f.relative_to(root / REL).parts
        area = parts[1] if len(parts)>2 else '(umbrella)'
        rows.append(dict(path=relative, module=module, area=area, bytes=len(raw),
                         lines=len(text.splitlines()), code_lines=sum(bool(x.strip()) for x in clean.splitlines()),
                         declaration_starts=len(ds), sha256=hashlib.sha256(raw).hexdigest()))
    seen, stack, unresolved = set(), ['IPRADerivations'], set()
    while stack:
        m=stack.pop()
        if m in seen: continue
        seen.add(m)
        if m not in modules:
            if m.startswith('IPRADerivations'): unresolved.add(m)
            continue
        stack.extend(modules[m])
    unreachable = sorted(set(modules)-seen)
    areas = collections.defaultdict(lambda: collections.Counter())
    for r in rows:
        areas[r['area']].update({k:r[k] for k in ['bytes','lines','code_lines','declaration_starts']})
        areas[r['area']]['files'] += 1
    summary = dict(snapshot=head, source_directory=REL.as_posix(),
                   limitations=['Static lexical inventory; not a Lean elaboration or kernel replay.',
                                'Declaration starts are not compiled constant counts.',
                                'No source-size or commit-count completion percentage is inferred.'],
                   lean_files=len(rows), source_bytes=sum(r['bytes'] for r in rows),
                   source_lines=sum(r['lines'] for r in rows),
                   nonblank_noncomment_lines=sum(r['code_lines'] for r in rows),
                   declaration_starts=len(decls), declaration_kinds=dict(collections.Counter(d['kind'] for d in decls)),
                   areas={k:dict(v) for k,v in sorted(areas.items())},
                   unreachable_from_umbrella=unreachable,
                   unresolved_internal_imports=sorted(unresolved),
                   external_imports=sorted(seen-set(modules)), trust_sensitive_occurrences=flags)
    (out/'source_metrics.json').write_text(json.dumps(summary,indent=2)+'\n')
    dump_csv(out/'source_inventory.csv', rows, list(rows[0]))
    dump_csv(out/'declaration_inventory.csv', decls, ['path','line','kind','name'])
    dump_csv(out/'trust_sensitive_tokens.csv', flags, ['path','line','token'])
    print(json.dumps({k:summary[k] for k in ['snapshot','lean_files','source_bytes','source_lines','nonblank_noncomment_lines','declaration_starts','declaration_kinds','areas','unreachable_from_umbrella','unresolved_internal_imports','trust_sensitive_occurrences']},indent=2))

if __name__ == '__main__':
    main()
