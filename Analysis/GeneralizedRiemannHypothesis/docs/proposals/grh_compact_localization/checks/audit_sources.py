#!/usr/bin/env python3
"""Audit the pinned Lean intervals, external lexical callers and import paths."""
from collections import deque
from hashlib import sha256
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
src = root / "src"
tf = "Lib.Adelic.TraceFormula."
first, second = tf+"FibreIntegral", tf+"CoprimeFactors"
ranges = [(first,226,584), (second,488,742)]
decl = re.compile(r"^\s*(?:(?:noncomputable|private|protected)\s+)*(?:lemma|theorem|def|structure)\s+([\w'.]+)", re.M)


def lean_code(s):
    # Preserve line numbers. Nested block comments, line comments and strings are blanked.
    res, i, depth, quoted = [], 0, 0, False
    while i < len(s):
        c, token = s[i], s[i:i+2]
        if not quoted and (depth or token == "/-"):
            if token == "/-":
                depth += 1
                res.extend("  ")
                i += 2
            elif token == "-/":
                depth -= 1
                res.extend("  ")
                i += 2
            else:
                res.append("\n" if c == "\n" else " ")
                i += 1
        elif not quoted and token == "--":
            end = s.find("\n",i)
            end = len(s) if end < 0 else end
            res.extend(" "*(end-i))
            i = end
        elif quoted and c == "\\" and i+1 < len(s):
            res.extend("  ")
            i += 2
        else:
            if c == '"':
                quoted = not quoted
                res.append(" ")
            else:
                res.append(" " if quoted and c != "\n" else c)
            i += 1
    return "".join(res)


files = {str(p.relative_to(src).with_suffix("")).replace("/","."): p for p in src.rglob("*.lean")}
graph = {}
declarations, patterns = set(), set()
for mod, a, b in ranges:
    data = files[mod].read_bytes()
    lines = lean_code(data.decode()).splitlines()[a-1:b]
    names = decl.findall("\n".join(lines))
    print(f"{mod}:{a}-{b}   physical {b-a+1}, nonblank code {sum(bool(x.strip()) for x in lines)}, declared names {len(names)}")
    print("  SHA-256 of complete file:", sha256(data).hexdigest())
    print("  declarations:", ", ".join(names))
    declarations.update(names)
    # Dot-notation projections with simple names may collide with other declarations.
    patterns.update(n.split(".")[-1] for n in names if len(n.split(".")[-1]) >= 10)
patterns.update(["eq_zero_of_coprime_factors","IsSlice","IsImage","fibreIntegral"])
word = re.compile(r"(?<![\w'])("+"|".join(map(re.escape, sorted(patterns)))+r")(?![\w'])")
print("\nExternal lexical occurrences of distinctive identifiers, after stripping comments:")
for mod, path in sorted(files.items()):
    raw = path.read_text()
    graph[mod] = [x for line in raw.splitlines() if line.startswith(("import ","public import "))
                  for x in line.partition("import ")[2].split() if x in files]
    if mod in (first,second) or not any(n in raw for n in patterns):
        continue
    for ln,line in enumerate(lean_code(raw).splitlines(),1):
        for n in word.findall(line):
            print(f"  {mod}:{ln} {n}")
print("\nShortest syntactic import path from Main, not an elaborated term dependency:")
q = deque([["Main"]])
seen = {"Main"}
while q:
    path = q.popleft()
    if path[-1] == second:
        print("  "+"\n  -> ".join(path))
        break
    for child in graph[path[-1]]:
        if child not in seen:
            seen.add(child)
            q.append(path+[child])
else:
    raise SystemExit("no import path")
