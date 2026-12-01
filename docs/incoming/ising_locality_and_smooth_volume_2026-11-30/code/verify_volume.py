#!/usr/bin/env python3
"""Exact checks for smooth_volume_complexity.tex (standard library only).

These finite checks are not a proof of the all-dimensional theorem.
Real polynomial expansion + ball monomial moments is independent of
permutation enumeration. Run from any directory; JSON is written beside
the manuscript, under verification/volume_checks.json.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import json
import random

Poly = dict[tuple[int, ...], F]


def add(a: Poly, b: Poly, scale: F = F(1)) -> Poly:
    out = dict(a)
    for e, c in b.items():
        out[e] = out.get(e, F(0)) + scale * c
        if not out[e]:
            del out[e]
    return out


def mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for e, c in a.items():
        for f, d in b.items():
            g = tuple(x + y for x, y in zip(e, f))
            out[g] = out.get(g, F(0)) + c * d
    return {e: c for e, c in out.items() if c}


def linear(coefficients: list[F]) -> Poly:
    d = len(coefficients)
    out: Poly = {}
    for j, c in enumerate(coefficients):
        if c:
            e = [0] * d
            e[j] = 1
            out[tuple(e)] = F(c)
    return out


def encoding_polynomial(matrix: list[list[F]]) -> Poly:
    """Expand (prod_i sum_j Xij xj) * prod_j xj in n real variables."""
    n = len(matrix)
    acc: Poly = {(0,) * n: F(1)}
    for row in matrix:
        acc = mul(acc, linear(row))
    shift = (1,) * n
    return {tuple(a + b for a, b in zip(e, shift)): c for e, c in acc.items()}


def rising(a: F, k: int) -> F:
    out = F(1)
    for j in range(k):
        out *= a + j
    return out


def weighted_ball_moment(e: tuple[int, ...]) -> F:
    """Normalized integral against (1-|z|^2)^(1/2) on real n-ball.

    The squared real coordinates and remaining vertical slice coordinate
    have Dirichlet parameters (1/2,...,1/2,3/2).
    """
    if any(j % 2 for j in e):
        return F(0)
    n = len(e)
    k = sum(e) // 2
    numerator = F(1)
    for j in e:
        numerator *= rising(F(1, 2), j // 2)
    return numerator / rising(F(n + 3, 2), k)


def integrate_real_polynomial(p: Poly) -> F:
    return sum((c * weighted_ball_moment(e) for e, c in p.items()), F(0))


def permanent(matrix: list[list[F]]) -> F:
    n = len(matrix)
    total = F(0)
    for sigma in permutations(range(n)):
        term = F(1)
        for i, j in enumerate(sigma):
            term *= matrix[i][j]
        total += term
    return total


def evaluate(p: Poly, point: list[F]) -> F:
    ans = F(0)
    for e, c in p.items():
        term = c
        for a, k in zip(point, e):
            term *= a ** k
        ans += term
    return ans


def derivative(p: Poly, j: int) -> Poly:
    out: Poly = {}
    for e, c in p.items():
        if e[j]:
            q = list(e)
            q[j] -= 1
            out[tuple(q)] = c * e[j]
    return out


def positive_definite_symmetric(a: list[list[F]]) -> bool:
    """Exact LDL elimination; no square roots or numerical tolerance."""
    n = len(a)
    b = [row[:] for row in a]
    for k in range(n):
        pivot = b[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(i, n):
                b[j][i] = b[i][j] = b[i][j] - b[i][k] * b[j][k] / pivot
    return True


def check_hessian(matrix: list[list[F]], p: Poly, point: list[F]) -> None:
    n = len(matrix)
    d = n
    m = (4 * n) ** n
    delta = F(1, 112 * n * n * m)
    value = evaluate(p, point)
    gradient = [evaluate(derivative(p, i), point) for i in range(d)]
    hessian = [[evaluate(derivative(derivative(p, i), j), point)
                for j in range(d)] for i in range(d)]
    r = 2 * delta * value + delta * delta * value * value
    dr = [2 * delta * (1 + delta * value) * v for v in gradient]
    ddr = [[2 * delta * (1 + delta * value) * hessian[i][j]
            + 2 * delta * delta * gradient[i] * gradient[j]
            for j in range(d)] for i in range(d)]
    q = sum(x * x for x in point)
    assert q <= 4
    # D^2G - (3/2) I on the x coordinates. The y eigenvalue is 2.
    h = [[F(1, 2) * (i == j) + (q - 1) * ddr[i][j]
          + 2 * r * (i == j) + 2 * point[i] * dr[j] + 2 * point[j] * dr[i]
          for j in range(d)] for i in range(d)]
    assert positive_definite_symmetric(h)
    assert 1 + delta * value > 0


def main() -> None:
    rng = random.Random(20261130)
    matrices: list[tuple[str, list[list[F]]]] = []
    for n in (1, 2, 3):
        for bits in product((0, 1), repeat=n * n):
            matrices.append((f"binary_{n}", [[F(bits[i * n + j])
                              for j in range(n)] for i in range(n)]))
    for n, count in ((1, 8), (2, 12), (3, 16), (4, 8)):
        for _ in range(count):
            matrix = [[F(rng.randint(-3, 3), 3) for _ in range(n)] for _ in range(n)]
            matrices.append((f"signed_rational_{n}", matrix))

    counts: dict[str, int] = {}
    max_monomials = 0
    symmetry_checks = 0
    hessian_checks = 0
    for label, matrix in matrices:
        n = len(matrix)
        p = encoding_polynomial(matrix)
        max_monomials = max(max_monomials, len(p))
        observed = integrate_real_polynomial(p)
        a_n = 1 / (2 ** n * rising(F(n + 3, 2), n))
        expected = a_n * permanent(matrix)
        assert observed == expected, (label, matrix, observed, expected)
        assert all(sum(e) == 2 * n for e in p)
        # Exact one-call recovery from normalized rational volume.
        delta = F(1, 4) / (112 * (2 * n + 1) ** 4 * (4 * n) ** n)
        normalized_volume = 1 + delta * observed
        assert (normalized_volume - 1) / (delta * a_n) == permanent(matrix)
        assert abs(normalized_volume - 1) <= delta
        counts[label] = counts.get(label, 0) + 1
        if label.startswith("signed"):
            point = [F(rng.randint(-2, 2), 4 * n) for _ in range(n)]
            value = evaluate(p, point)
            assert evaluate(p, [-x for x in point]) == value
            q = sum(x * x for x in point)
            assert abs(value) <= q ** n
            symmetry_checks += 1
            if n <= 2:
                for point2 in ([F(0)] * n, point,
                               [F(2)] + [F(0)] * (n - 1)):
                    check_hessian(matrix, p, point2)
                    hessian_checks += 1

    normalizations = []
    for n in range(1, 21):
        a = 1 / (2 ** n * rising(F(n + 3, 2), n))
        denominator = 1
        for j in range(n):
            denominator *= n + 3 + 2 * j
        assert a == F(1, denominator)
        normalizations.append({"n": n, "a_n": str(a)})
    assert normalizations[0]["a_n"] == "1/4"
    assert normalizations[1]["a_n"] == "1/35"

    out = {
        "status": "PASS",
        "method": "Exact rational real-polynomial expansion and independent monomial ball integration",
        "matrix_cases": counts,
        "total_matrix_cases": len(matrices),
        "maximum_expanded_real_monomials": max_monomials,
        "symmetry_checks": symmetry_checks,
        "exact_hessian_LDL_checks": hessian_checks,
        "normalization_checks": normalizations,
        "limits": "Finite verification only. No Lean build or all-dimensional formal verification. The manuscript supplies the general proof."
    }
    destination = Path(__file__).resolve().parent.parent / "verification" / "volume_checks.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({k: v for k, v in out.items() if k != "normalization_checks"}, indent=2))


if __name__ == "__main__":
    main()
