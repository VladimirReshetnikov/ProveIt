#!/usr/bin/env python3
"""Exact arithmetic certificate for a recombination output.

No third-party dependencies. The test constructs the diagonal directly from
the finite Binomial(16, 1/10000) donor law, then proves the claimed comparisons
using Fraction arithmetic. The X-state equivalence is proved in the paper.
"""
from fractions import Fraction
from math import comb
import json


def rational(x):
    return {"numerator": x.numerator, "denominator": x.denominator}


def main():
    n, donors = 3, 16
    epsilon = Fraction(1, 10000)
    diagonals = []
    for k in range(n + 1):
        value = Fraction(0)
        for active in range(donors + 1):
            prob = comb(donors, active) * epsilon**active * (1-epsilon)**(donors-active)
            one_probability = Fraction(active, donors)
            value += prob * one_probability**k * (1-one_probability)**(n-k)
        diagonals.append(value)
    q = Fraction(1, donors**(n-1))
    z_squared = q*q*epsilon*(1-epsilon)
    d0, d1, d2, d3 = diagonals
    expected = [Fraction(v, 25600000000000) for v in
                [25592790674979, 2249565021, 150194979, 10045021]]
    assert diagonals == expected
    assert sum(comb(n, k)*d for k, d in enumerate(diagonals)) == 1
    assert all(d >= 0 for d in diagonals)
    assert z_squared <= d0*d3  # the sole coherent block is positive
    assert d1*d2 < z_squared < 9*d1*d2
    report = {
        "n": n, "binary_rounds": 4, "effective_donors": donors,
        "epsilon": rational(epsilon),
        "diagonal_per_word_by_hamming_weight": [rational(d) for d in diagonals],
        "corner_coherence_squared": rational(z_squared),
        "NPT_margin_squared": rational(z_squared-d1*d2),
        "biseparability_margin_squared": rational(9*d1*d2-z_squared),
        "trace_one": True,
        "positive_semidefinite": True,
        "biseparable_by_exact_one_coherence_criterion": True,
        "NPT_across_every_bipartition": True,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
