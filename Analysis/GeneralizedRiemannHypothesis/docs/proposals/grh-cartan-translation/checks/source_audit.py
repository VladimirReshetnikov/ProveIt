#!/usr/bin/env python3
"""Read-only source cross-reference for the Cartan-map replacement. Uses stdlib."""
from bisect import bisect_left
import argparse
from collections import defaultdict, deque
from pathlib import Path
import re
import subprocess

def lean_code(source):
    # Preserve line breaks and character positions while dropping nested comments,
    # string contents, and line comments. The project uses ordinary Lean strings.
    i, depth, quoted, result = 0, 0, False, []
    while i < len(source):
        pair = source[i:i + 2]
        c = source[i]
        if not quoted and pair == '/-':
            depth += 1
            result.append('  ')
            i += 2
        elif depth and pair == '-/':
            depth -= 1
            result.append('  ')
            i += 2
        elif not depth and not quoted and pair == '--':
            end = source.find('\n', i)
            if end < 0:
                end = len(source)
            result.append(' ' * (end - i))
            i = end
        elif not depth and quoted and c == '\\' and i + 1 < len(source):
            result.append('  ')
            i += 2
        else:
            if not depth and c == '"':
                quoted = not quoted
                result.append(' ')
            else:
                result.append(c if c == '\n' or not (depth or quoted) else ' ')
            i += 1
    return ''.join(result)

DECL = re.compile(r"^(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected|noncomputable|unsafe|local|partial|nonrec|opaque)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+([\w.'₀-₉]+)", re.M)
WORD = re.compile(r"[\w'₀-₉]+")
START = "eq_one_of_eq_one_on_isHigmanProjective"
END = "grh"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path)
    args = parser.parse_args()
    root = args.repository.resolve()
    base = root / 'Analysis/GeneralizedRiemannHypothesis'
    src = base / 'Lean/grh/src'
    print('Git commit:', subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True).strip())
    names = defaultdict(list)
    blocks = []
    for f in sorted(src.rglob('*.lean')):
        code = lean_code(f.read_text())
        matches = list(DECL.finditer(code))
        newlines = [m.start() for m in re.finditer(r'\n', code)]
        for j, m in enumerate(matches):
            name = m[1].strip(".").split('.')[-1]
            body = code[m.end():matches[j+1].start() if j+1 < len(matches) else len(code)]
            line = bisect_left(newlines,m.start()) + 1
            idx = len(blocks)
            blocks.append((name,f.relative_to(src),line,body))
            names[name].append(idx)
    edges = defaultdict(list)
    for idx, (_, f, line, body) in enumerate(blocks):
        newlines = [m.start() for m in re.finditer(r'\n', body)]
        for token in WORD.finditer(body):
            ident = token[0]
            if ident in names and len(names[ident]) == 1 and (len(ident)>=8 or ident == END):
                edges[names[ident][0]].append((idx,line+bisect_left(newlines,token.start())))
    start, = names[START]
    goal, = names[END]
    seen = {start:None}
    q = deque([start])
    while q and goal not in seen:
        for nxt, line in edges[q[0]]:
            if nxt not in seen:
                seen[nxt] = (q[0],line)
                q.append(nxt)
        q.popleft()
    if goal not in seen:
        raise RuntimeError('Cross-reference path absent; reachable=' + str(len(seen)) + ' sampled: ' + ', '.join(blocks[j][0] for j in list(seen)[-50:]))
    path = []
    while goal != start:
        prev, line = seen[goal]
        path.append((prev,goal,line))
        goal = prev
    print('\nLexical call sites (nearest preceding recognized declaration); not a Lean kernel dependency dump:')
    for p,n,line in reversed(path):
        before = blocks[p][0]
        after,f,_,_ = blocks[n]
        print(f'{f}:{line}\t{after}\tuses {before}')
    print('\nProposal corpus inventory and targeted full-text search:')
    pattern = re.compile(r'Cartan[ -]map|Higman|Burnside|parallel hyperplanes|CartanMap|CocycleCounts|distinct ordered tuples|periodic complex|truncated monomials|ordered tuple|marked translation|triangular basis|Cartan descent',re.I)
    for directory in sorted((base/'docs/proposals').iterdir()):
        if not directory.is_dir(): continue
        files = [f for f in directory.rglob('*') if f.is_file() and f.suffix.lower() != '.pdf']
        print(f'{directory.name}: {len(files)} text files')
        for f in sorted(files):
            for i, line in enumerate(f.read_text(errors='replace').splitlines(),1):
                if pattern.search(line):
                    print(f'  {f.relative_to(directory)}:{i}  {line.strip()[:220]}')
if __name__ == '__main__':
    main()
