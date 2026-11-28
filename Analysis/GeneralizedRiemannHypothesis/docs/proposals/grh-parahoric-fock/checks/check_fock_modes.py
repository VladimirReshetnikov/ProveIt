#!/usr/bin/env python3
"""Exact finite checks for the polynomial and mixed-sign circle action.

The input polynomial is times the Gaussian. A pair (hol,anti) indexes powers
of each physical coordinate and its conjugate. The computation integrates a
Laurent polynomial on the circle by retaining its constant term. Independently,
the normalized complex Gaussian monomial moment is zero off the diagonal and
equals k! on the diagonal, giving the coefficients in the paper.
"""

from fractions import Fraction
from itertools import product
from math import factorial, prod


def multiplier_by_rotation(signs, alpha, n):
    """Integrate the finite circle kernel times the rotated signed monomial."""
    physical = tuple((0, a) if positive else (a, 0)
                     for positive, a in zip(signs, alpha))
    power = sum((-1 if positive else 1) * (hol - anti)
                for positive, (hol, anti) in zip(signs, physical))
    occurrences = sum(i - j + power == 0
                      for i in range(n + 1) for j in range(n + 1))
    return Fraction(occurrences, n + 1)


def scalar_gaussian_moment(hol, anti):
    return factorial(hol) if hol == anti else 0


def multiplier_by_gaussian(signs, alpha, beta, n):
    """Output at beta from the coefficient integral applied to input alpha."""
    if sum(beta) > n:
        return Fraction(0)
    moments = []
    for positive, a, b in zip(signs, alpha, beta):
        hol, anti = (b, a) if positive else (a, b)
        moments.append(scalar_gaussian_moment(hol, anti))
    return (Fraction(n + 1 - sum(beta), n + 1)
            * Fraction(prod(moments), prod(map(factorial, beta))))


def main():
    checks = 0
    for dimension in range(4):
        indices = [a for a in product(range(5), repeat=dimension) if sum(a) <= 4]
        for signs in product([False, True], repeat=dimension):
            for n in range(7):
                for alpha in indices:
                    rotate = multiplier_by_rotation(signs, alpha, n)
                    for beta in indices:
                        gaussian = multiplier_by_gaussian(signs, alpha, beta, n)
                        assert gaussian == (rotate if alpha == beta else 0)
                        checks += 1
    assert multiplier_by_rotation((True, False), (1, 1), 1) == 0
    assert multiplier_by_rotation((True, False), (1, 1), 3) == Fraction(1, 2)
    print(f"{checks:,} exact circle/Gaussian coefficient comparisons passed")
    print("Dimensions 0–3; all signs; both polynomial degrees 0–4; cutoff 0–6")


if __name__ == "__main__":
    main()
