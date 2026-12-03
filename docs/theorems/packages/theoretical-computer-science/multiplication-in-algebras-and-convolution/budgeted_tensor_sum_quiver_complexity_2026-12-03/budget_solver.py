#!/usr/bin/env python3
"""Exact rational solver for the conditional budget exponent (not circuit synthesis)."""
import argparse, json
from fractions import Fraction
from pathlib import Path
from verify import frontier


def rational(v):
    if isinstance(v, float):
        raise ValueError('Use rational strings or integers, not JSON floats')
    return Fraction(v)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    args=parser.parse_args()
    obj=json.loads(args.input.read_text())
    rows=[tuple(map(rational,row)) for row in obj['rows']]
    budgets=list(map(rational,obj['budgets']))
    if not rows or len(rows)!=len(budgets) or any(len(row)!=3 for row in rows):
        raise ValueError('Supply k rows of length 3 and k budgets')
    if any(x<0 for row in rows for x in row) or any(b<0 for b in budgets):
        raise ValueError('All exponents must be nonnegative')
    if any(not any(row[j]>0 for row in rows) for j in range(3)):
        raise ValueError('Each coordinate must occur in some resource')
    merge=all(sum(row)<=2 for row in rows)
    val,w=frontier(rows,budgets,merge)
    if merge:w=(Fraction(0),*w)
    print(json.dumps({'conditional_exact_exponent':str(val), 'approximate_exponent':float(val),
                      'multiplicity_exponent':str(w[0]),'matrix_index_exponents':list(map(str,w[1:])),
                      'one_block_consolidation':merge},indent=2))
if __name__=='__main__':main()
