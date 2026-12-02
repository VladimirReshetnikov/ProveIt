#!/usr/bin/env python3
"""Check the finite arithmetic for the three-curve example in twist-ranks.tex.

The models, conductors, and base analytic ranks are LMFDB inputs. We check
their model invariants and the complete character table, without numerical
evaluation of twisted L-functions. Uses only the Python standard library.
"""
from collections import Counter
from fractions import Fraction
from math import gcd, prod

# label, [a1, a2, a3, a4, a6], conductor, expected minimal discriminant
CURVES = (
    ("20.a1", (0, 1, 0, -41, -116), 20, 2000),
    ("14.a1", (1, 0, 1, -2731, -55146), 14, 25088),
    ("70.a1", (1, -1, 1, -268, -1619), 70, 120050),
)


def invariants(coefficients):
    a1, a2, a3, a4, a6 = coefficients
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = (b2 * b6 - b4 * b4) // 4
    c4 = b2 * b2 - 24 * b4
    disc = -b2 * b2 * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
    return disc, Fraction(c4**3, disc)


def chi_at_prime(d, p):
    """(d/p), including the Kronecker symbol at 2; d is coprime to 70."""
    if p == 2:
        return 1 if d % 8 in (1, 7) else -1
    return 1 if pow(d, (p - 1) // 2, p) == 1 else -1


def root_bit(d, conductor):
    """The base sign is +1 for each curve, and d is positive."""
    factors = {14: (2, 7), 20: (2, 2, 5), 70: (2, 5, 7)}
    assert prod(factors[conductor]) == conductor
    sign = prod(chi_at_prime(d, p) for p in factors[conductor])
    return (1 - sign) // 2


def main():
    odd_poles = []
    for label, coefficients, _, expected_disc in CURVES:
        disc, j = invariants(coefficients)
        assert disc == expected_disc
        denominator = j.denominator
        poles = set()
        for p in (2, 5, 7):
            if denominator % p == 0 and p != 2:
                poles.add(p)
            while denominator % p == 0:
                denominator //= p
        assert denominator == 1
        odd_poles.append(poles)
        print(f"{label}: discriminant {disc}, j = {j}")
    assert odd_poles == [{5}, {7}, {5, 7}]

    counts = Counter()
    for d in range(1, 281):
        if d % 4 == 1 and gcd(d, 35) == 1:
            bits = tuple(root_bit(d, conductor) for _, _, conductor, _ in CURVES)
            counts[bits] += 1
    expected = {(0, 0, 0): 12, (0, 1, 1): 12, (1, 0, 1): 12, (1, 1, 0): 12}
    assert counts == expected
    print("Root-number bits over the 48 admissible residues modulo 280")
    for bits, count in sorted(counts.items()):
        print(f"{bits}: {count}")


if __name__ == "__main__":
    main()
