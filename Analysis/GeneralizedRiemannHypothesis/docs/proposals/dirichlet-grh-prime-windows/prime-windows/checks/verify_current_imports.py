#!/usr/bin/env python3
"""Verify source hashes and the two import cuts. Pass the pinned Lean/grh/src directory."""
import hashlib
import json
from pathlib import Path
import re
import sys

base = Path(sys.argv[1]); expected = json.loads((Path(__file__).resolve().parents[1]/'evidence'/'source-blobs.json').read_text())
paths = {p.relative_to(base).as_posix(): p for p in base.rglob('*.lean')}
assert set(paths) == set(expected), 'source file inventory mismatch'
imports = re.compile(r'^(?:(?:public|private|meta)\s+)*import\s+([\w.]+)', re.M)
graph = {}
for name, path in sorted(paths.items()):
    data = path.read_bytes()
    blob_hash = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    assert blob_hash == expected[name], f'hash mismatch: {name}'
    graph[name[:-5].replace('/', '.')] = imports.findall(data.decode())

def reachable(cut):
    stack = ['Main']; seen = set()
    while stack:
        vertex = stack.pop()
        if vertex in seen:
            continue
        seen.add(vertex)
        stack.extend(child for child in graph[vertex] if child in graph and (vertex, child) not in cut)
    return seen

z = 'Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion'; g = 'Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth'
p = 'New.Reduction.Zeros.PrimeNumberTheorem'; w = 'Lib.Analytic.Primes'
basecase = reachable(set()); without_w = reachable({(w,z)}); without_both = reachable({(w,z),(p,z)})
assert len(graph) == 808 and len(basecase) == 805
assert p not in basecase and basecase - without_w == {z,g} and without_w == without_both
print('Verified 808 Git blobs; 805 reachable from Main, 803 after either cut.')
print('Newly unreachable: ' + ', '.join(sorted(basecase - without_w)))
