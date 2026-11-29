#!/usr/bin/env python3
"""Audit source identities, callers, and candidate physical spans at the report pin."""
import argparse
from collections import deque
import hashlib
import json
import re
from pathlib import Path

PIN = 'cb598e155abe988e665222b7865f30f2c10bebef'
PREFIX = Path('Analysis/GeneralizedRiemannHypothesis')
CURVE = Path('New/Derivatives/Sharpness/OneCurve.lean')
FILES = [CURVE, Path('Lib/CM/FormalGroup/FormalParameter.lean'),
         Path('Lib/CM/Integrality/LogTheta.lean'),
         Path('New/Derivatives/Sharpness/LeastValuation.lean'),
         Path('New/Derivatives/Sharpness/Cases.lean'),
         Path('New/Derivatives/Sharpness/BoundAttained.lean'),
         Path('New/OneLift/HeckeValues/TwistedValueHeights.lean')]


def code_lines(text):
    # Remove nested Lean block and single-line comments, preserving line numbers.
    out, depth = [], 0
    for line in text.splitlines():
        chars, i = [], 0
        while i < len(line):
            token = line[i:i+2]
            if token == '/-':
                depth += 1
                i += 2
            elif depth and token == '-/':
                depth -= 1
                i += 2
            elif not depth and token == '--':
                break
            else:
                if not depth:
                    chars.append(line[i])
                i += 1
        out.append(''.join(chars))
    return out


def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('checkout', type=Path)
    root = parser.parse_args().checkout / PREFIX
    src = root / 'Lean/grh/src'
    original = (src / CURVE).read_text()
    target = code_lines(original)
    pattern = re.compile(r'^(?:noncomputable )?(?:def|lemma|theorem) ([\w]+)')
    names = {m.group(1): i for i, line in enumerate(target, 1) if (m := pattern.match(line))}
    uses = {name: [] for name in names}
    words = re.compile(r'\b(?:'+'|'.join(names)+r')\b')
    paths = list(src.rglob('*.lean'))
    for path in paths:
        if path == src / CURVE:
            continue
        data = path.read_text()
        if not words.search(data):
            continue
        for line_no,line in enumerate(code_lines(data),1):
            for name in set(words.findall(line)):
                uses[name].append(f'{path.relative_to(src)}:{line_no}')
    # Import reachability is useful for locating modules. It measures a
    # module dependency, separately from the explicit declaration call sites.
    imports = {}
    for path in paths:
        module = '.'.join(path.relative_to(src).with_suffix('').parts)
        imports[module] = re.findall(r'^import +([\w.]+)', path.read_text(), re.MULTILINE)
    queue = deque(['Main'])
    previous = {'Main': None}
    while queue:
        parent = queue.popleft()
        for child in imports.get(parent, []):
            if child in imports and child not in previous:
                previous[child] = parent
                queue.append(child)
    dependency_paths = {}
    for target in ['New.Derivatives.Sharpness.OneCurve',
                   'Lib.LocalGL.Shintani.CosetDescent',
                   'Lib.GaloisRep.KillingPolynomials']:
        chain = [target]
        while previous[chain[-1]] is not None:
            chain.append(previous[chain[-1]])
        dependency_paths[target] = chain[::-1]
    spans = [[80,129],[131,221],[234,274],[309,350]]
    print(json.dumps(dict(reference_commit=PIN, lean_files_scanned=len(paths),
        physical_file_lines=len(original.splitlines()),
        source_blobs={str(p):git_blob((src/p).read_bytes()) for p in FILES},
        candidate_intervals=[dict(start=a,end=b,physical=b-a+1,
                nonblank_comment_stripped=sum(bool(x.strip()) for x in target[a-1:b]))
                for a,b in spans], declarations=names,
        external_textual_code_hits=uses,
        import_paths_from_main=dependency_paths,
        proposals=sorted(p.name for p in (root/'docs/proposals').iterdir() if p.is_dir())),
        indent=2))


if __name__ == '__main__':
    main()
