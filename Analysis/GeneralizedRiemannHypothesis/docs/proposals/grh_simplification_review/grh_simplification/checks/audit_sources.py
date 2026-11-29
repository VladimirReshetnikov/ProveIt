#!/usr/bin/env python3
"""Reproduce physical source counts and static local import closure.

This is a textual audit, not an elaborated dependency graph or a Lean build.
Run on the src directory of the pinned ProveIt checkout.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess

from audit_cft import strip_comments_strings

PIN = '9f4baafefb9e7b63eddc520f55747daf0ed20623'
THETA = 'Lib/Shimura/ThetaNormality/NormalGeneration.lean'
PROOFS = [
    ('exists_smul_thetaNorm_eq', 360, 411, 366),
    ('mem_of_mem_normBall', 417, 432, 421),
    ('finrank_reduction_eq', 569, 635, 575),
    ('thetaNorm_lt_iff_coords', 644, 709, 647),
]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('src', type=Path)
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    src = args.src.resolve()
    observed = subprocess.run(['git', '-C', str(src), 'rev-parse', 'HEAD'],
                              text=True, capture_output=True, check=True).stdout.strip()
    if observed != PIN:
        raise SystemExit(f'Expected source commit {PIN}; found {observed}')
    files = sorted(src.rglob('*.lean'))
    by_module = {str(p.relative_to(src).with_suffix('')).replace('/', '.'): p
                 for p in files}
    imports = {}
    physical, nonblank_code = 0, 0
    for name, path in by_module.items():
        raw = path.read_text()
        code = strip_comments_strings(raw)
        physical += len(raw.splitlines())
        nonblank_code += sum(bool(line.strip()) for line in code.splitlines())
        found = []
        for line in code.splitlines():
            m = re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(.+)$', line)
            if m:
                found.extend(t for t in m.group(1).split() if t in by_module)
        imports[name] = found
    pending, closure = ['Main'], set()
    while pending:
        name = pending.pop()
        if name in closure:
            continue
        closure.add(name)
        pending.extend(imports.get(name, []))
    outside = [dict(module=name, physical_lines=len(by_module[name].read_text().splitlines()))
               for name in sorted(set(by_module) - closure)]
    text = (src / THETA).read_text()
    code_lines = strip_comments_strings(text).splitlines()
    targets = []
    for name, start, end, body in PROOFS:
        targets.append(dict(name=name, declaration_start=start, end=end, proof_start=body,
                            theorem_physical_lines=end-start+1,
                            proof_physical_lines=end-body+1,
                            proof_nonblank_code_lines=sum(bool(l.strip())
                                                          for l in code_lines[body-1:end])))
    source_paths = [THETA, 'Lib/ClassField/Global/CMSplittingCharacters.lean',
                    'New/Spanning/MainTerm/GlobalSieve.lean',
                    'New/Spanning/MainTerm/Frequencies.lean', 'Main.lean', 'Statements.lean',
                    'New/Reduction/MainInequality.lean', 'Lib/Shimura/ArcExtension.lean',
                    'Lib/General/LinearAlgebra/MatrixNormBounds.lean']
    result = dict(pin=PIN, source_files=len(files), physical_lines=physical,
                  lexical_nonblank_code_lines=nonblank_code,
                  static_main_import_closure=len(closure), outside_main_closure=outside,
                  theta_proofs=targets,
                  theta_proof_physical_total=sum(t['proof_physical_lines'] for t in targets),
                  theta_proof_code_total=sum(t['proof_nonblank_code_lines'] for t in targets),
                  theta_theorem_physical_total=sum(t['theorem_physical_lines'] for t in targets),
                  sources=[dict(path=p, sha256=sha(src/p)) for p in source_paths],
                  limits='Textual import and identifier analysis; not elaborated Lean dependency analysis.')
    rendered = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(rendered)
    print(rendered)


if __name__ == '__main__':
    main()
