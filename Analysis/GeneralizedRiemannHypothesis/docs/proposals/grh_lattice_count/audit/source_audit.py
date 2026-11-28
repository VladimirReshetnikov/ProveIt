#!/usr/bin/env python3
"""Textual caller inventory for the pinned Lean subtree. Does not elaborate Lean."""
import argparse
from pathlib import Path
import re

TARGET = "New/Spanning/RemainingTerms/LatticesOfCorank.lean"
GROUPS = {
    "replace": "mem_smul_intVectors_iff sub_mem_smul_intVectors_of_values encard_le_of_vecMul_mem_smul encard_rowVanishesModPiN_le exists_saturatedLattice_encard_rowVanishesModPiN_le mul_inv_pow_le_of_mul_le sum_discWeightIfRowVanishes_eq_encard_mul exists_sum_discWeightIfRowVanishes_le tsum_index_saturatedLattice_le".split(),
    "reuse": "inv_mul_mem_of_inverseRowsCongruent genIndex_piN_eq_pow one_le_sublatticeDiscriminant_unimodular".split(),
    "retain_interface": "sum_tsum_discWeightIfRowVanishes_le sum_discriminant_inv_le".split(),
}
NAMES = {sym: group for group, syms in GROUPS.items() for sym in syms}
def without_comments(source):
    """Mask nested Lean block comments, line comments and quoted strings."""
    out = []
    i = depth = 0
    quoted = False
    while i < len(source):
        pair = source[i:i+2]
        c = source[i]
        if depth:
            if pair in ('/-', '-/'):
                depth += 1 if pair == '/-' else -1
                out.append('  ')
                i += 2
            else:
                out.append('\n' if c == '\n' else ' ')
                i += 1
        elif quoted:
            if c == '\\' and i + 1 < len(source):
                out.append('  ')
                i += 2
            else:
                quoted = c != '"'
                out.append('\n' if c == '\n' else ' ')
                i += 1
        elif pair == '/-':
            depth = 1
            out.append('  ')
            i += 2
        elif pair == '--':
            j = source.find('\n', i)
            if j < 0:
                j = len(source)
            out.append(' ' * (j-i))
            i = j
        else:
            quoted = c == '"'
            out.append(' ' if quoted else c)
            i += 1
    return ''.join(out)
def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("src", type=Path, help="Lean/grh/src")
    args = p.parse_args()
    if not (args.src/TARGET).is_file():
        p.error("supply the directory containing New/ and Lib/")
    patt = re.compile(r'(?<![\w])(?:'+'|'.join(map(re.escape,NAMES))+r')(?![\w])')
    print("role\tidentifier\tfile\tline\toccurrence")
    for path in sorted(args.src.rglob('*.lean')):
        src = without_comments(path.read_text())
        for n,line in enumerate(src.splitlines(),1):
            for sym in patt.findall(line):
                kind = "declaration" if re.search(r"\b(?:lemma|theorem)\s+"+re.escape(sym)+r"\b",line) else "reference"
                print(f"{NAMES[sym]}\t{sym}\t{path.relative_to(args.src)}\t{n}\t{kind}")
if __name__ == "__main__":
    main()
