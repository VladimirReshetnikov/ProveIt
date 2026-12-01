#!/usr/bin/env python3
"""Exact rational certificate for the 13-sign example in the manuscript.

Python standard library only. No floating-point sampling enters the proof that
9 <= |P(exp(it))|^2 <= 25 for every real t. The certificate uses positivity
of Bernstein coefficients on a partition of [-1, 1].

This verifies the explicit example and algebraic identities. The general
infinite-dimensional and asymptotic theorems are proved in the manuscript;
this script is not a formal verification of those theorems.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json

SIGNS = [1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1]


def add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) +
            (q[i] if i < len(q) else 0) for i in range(n)]


def scale(p, c):
    return [c * x for x in p]


def chebyshev_polynomials(n):
    out = [[1], [0, 1]]
    for k in range(1, n):
        out.append(add([0] + scale(out[k], 2), scale(out[k - 1], -1)))
    return out[:n + 1]


def bernstein_coefficients(p, left, right):
    """p(left+(right-left)t) = sum b_i binom(d,i)t^i(1-t)^(d-i)."""
    d = len(p) - 1
    powers = [sum(Q(p[j]) * comb(j, k) * left ** (j - k) *
                  (right - left) ** k for j in range(k, d + 1))
              for k in range(d + 1)]
    return [sum(powers[k] * Q(comb(i, k), comb(d, k))
                for k in range(i + 1)) for i in range(d + 1)]


def multiply(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B)))
             for j in range(len(B[0]))] for i in range(len(A))]


def bareiss_determinant(A):
    A = [list(map(int, row)) for row in A]
    n, last, sign = len(A), 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            pivot = next((i for i in range(k + 1, n) if A[i][k]), None)
            if pivot is None:
                return 0
            A[k], A[pivot] = A[pivot], A[k]
            sign *= -1
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = A[i][j] * pivot - A[i][k] * A[k][j]
                assert numerator % last == 0
                A[i][j] = numerator // last
        for i in range(k + 1, n):
            A[i][k] = 0
        last = pivot
    return sign * A[-1][-1]


def main():
    n = len(SIGNS)
    correlations = [sum(SIGNS[j] * SIGNS[j + h] for j in range(n - h))
                    for h in range(n)]
    assert correlations == [13, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]

    # Since the odd correlations vanish, x = cos(2t) gives |P|^2 = q(x).
    cheb = chebyshev_polynomials(6)
    polynomial = [13]
    for k in range(1, 7):
        polynomial = add(polynomial, scale(cheb[k], 2))
    assert polynomial == [11, 6, 24, -32, -80, 32, 64]
    lower_polynomial = add(polynomial, [-9])

    intervals = []
    for j in range(16):
        left, right = Q(-1) + Q(j, 8), Q(-1) + Q(j + 1, 8)
        coefficients = bernstein_coefficients(lower_polynomial, left, right)
        assert min(coefficients) > 0
        intervals.append({
            "left": str(left), "right": str(right),
            "bernstein_coefficients": list(map(str, coefficients)),
            "minimum_coefficient": str(min(coefficients)),
        })
    minimum = min(Q(row["minimum_coefficient"]) for row in intervals)
    assert minimum == Q(1, 16)

    # Upper bound follows term by term from cos(2kt) <= 1.
    upper = correlations[0] + 2 * sum(abs(x) for x in correlations[1:])
    assert upper == 25
    a, b = Q(9, 13), Q(25, 13)
    F = Q(n * n, 2 * sum(x * x for x in correlations[1:]))
    K = (a + b - 1) / (a * b)
    nu_lower, nu_upper = 1 + 1 / (b * F), 1 + 1 / (a * F)
    assert F == Q(169, 12)
    assert K == Q(91, 75)
    assert nu_lower == Q(337, 325)
    assert nu_upper == Q(43, 39)

    # Exact period-13 example: C^T C = 12 I + J.
    C = [[SIGNS[(i - j) % n] for j in range(n)] for i in range(n)]
    CT = list(map(list, zip(*C)))
    gram_raw = multiply(CT, C)
    assert gram_raw == [[12 * (i == j) + 1 for j in range(n)] for i in range(n)]
    G = [[Q(v, n) for v in row] for row in gram_raw]
    Gi = [[Q(13, 12) * ((i == j) - Q(1, 25)) for j in range(n)]
          for i in range(n)]
    assert multiply(G, Gi) == [[Q(i == j) for j in range(n)] for i in range(n)]
    assert all(Gi[i][i] == Q(26, 25) for i in range(n))
    det_C = abs(bareiss_determinant(C))
    assert det_C == 5 * 12 ** 6

    result = {
        "status": "PASS: exact rational certificate",
        "scope": "Explicit 13-sign example; not a machine proof of the general theorem",
        "signs": SIGNS, "aperiodic_correlations_including_zero": correlations,
        "polynomial_coefficients_ascending": polynomial,
        "proof_variable": "x = cos(2t)",
        "uniform_raw_spectrum_bounds": [9, 25],
        "bernstein_subdivision_count": 16,
        "minimum_bernstein_coefficient_for_q_minus_9": str(minimum),
        "certified_stronger_lower_bound": str(9 + minimum),
        "spectral_a": str(a), "spectral_b": str(b), "merit_factor": str(F),
        "chord_variance_upper_bound": str(K),
        "bilateral_worst_nuisance_variance_lower_bound": str(nu_lower),
        "bilateral_worst_nuisance_variance_upper_bound": str(nu_upper),
        "period_13_exact_variance_factor": "26/25",
        "period_13_absolute_determinant": det_C,
        "interval_certificate": intervals,
    }
    destination = Path(__file__).with_name("certificate.json")
    destination.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print("PASS: exact polynomial positivity on all of [-1,1]")
    print("PASS: exact autocorrelation, merit-factor, and variance-bound identities")
    print("PASS: exact cyclic Gram, inverse, and determinant identities")
    print("Worst bilateral nuisance variance factor <= 43/39")
    print("Certificate: " + destination.name)


if __name__ == "__main__":
    main()
