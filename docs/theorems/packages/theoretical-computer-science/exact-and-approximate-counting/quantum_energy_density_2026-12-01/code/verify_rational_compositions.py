#!/usr/bin/env python3
"""Exact noncommutative order checks for the rational palindrome recursion.

Words in two free noncommuting letters are stored explicitly. The checks
verify the claimed coefficients through the stated order; they do not
replace the arbitrary-order inductive proof.
"""
from fractions import Fraction as F
from math import factorial
import json
import argparse
from pathlib import Path


def mul(a, b, cutoff):
    result = {}
    for u, x in a.items():
        for v, y in b.items():
            if len(u) + len(v) <= cutoff:
                w = u + v
                result[w] = result.get(w, F(0)) + x*y
    return {w: x for w, x in result.items() if x}


def power(a, exponent, cutoff):
    result = {'': F(1)}
    while exponent:
        if exponent & 1:
            result = mul(result, a, cutoff)
        exponent //= 2
        if exponent:
            a = mul(a, a, cutoff)
    return result


def rescale(a, scale):
    return {w: x * scale**len(w) for w, x in a.items()}


def exp_letter(letter, scale, cutoff):
    return {letter*m: scale**m / factorial(m) for m in range(cutoff+1)}


def formula(p, cutoff):
    if p == 1:
        a = exp_letter('A', F(-1, 2), cutoff)
        b = exp_letter('B', F(-1), cutoff)
        return mul(mul(a, b, cutoff), a, cutoff)
    low = formula(p-1, cutoff)
    q = 2**(2*p-2)
    a = F(1, 2**(2*p-1)-2)
    left = power(rescale(low, a), q, cutoff)
    middle = rescale(low, -2*a)
    return mul(mul(left, middle, cutoff), left, cutoff)


def expected(cutoff):
    out = {'': F(1)}
    words = ['']
    for m in range(1, cutoff+1):
        words = [w+letter for w in words for letter in 'AB']
        for w in words:
            out[w] = F((-1)**m, factorial(m))
    return out


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', default=str(Path(__file__).with_name('rational_composition_checks.json')))
    args = parser.parse_args()
    records = []
    for p in (1, 2, 3):
        cutoff = 2*p
        actual = formula(p, cutoff)
        target = expected(cutoff)
        errors = {w: str(actual.get(w, F(0))-target.get(w, F(0)))
                  for w in actual.keys() | target.keys()
                  if actual.get(w, F(0)) != target.get(w, F(0))}
        assert not errors
        records.append({'order': 2*p, 'free_words_checked': len(target),
                        'all_coefficients_equal': True})
    path = Path(args.output)
    path.write_text(json.dumps(records, indent=2)+'\n')
    print(json.dumps(records, indent=2))
