#!/usr/bin/env python3
"""Exact finite checks; no empirical claim about the imported asymptotic bound."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import random
from reference import (Jet, eye, inverse_and_det, bareiss_det, permutation_det,
                       triangle_jets, matmul, trace, block_ldl_statistics,
                       gram_jets, transpose, subtract)


def main():
    rng = random.Random(20261201)
    checks = {"jet_algebra": 0, "triangle_coefficients": 0,
              "independent_leibniz": 0, "block_elimination": 0,
              "bandwidth_floor_bounds": 0, "edge_cases": 0,
              "gram_coefficients": 0, "gram_exponent_inequalities": 0}
    for _ in range(40):
        a, b, c = [Jet([rng.randint(-3, 3) for _ in range(8)]) for _ in range(3)]
        assert a*(b+c) == a*b+a*c
        assert a*(b*c) == (a*b)*c
        if a.unit():
            assert a*a.reciprocal() == Jet(1)
        checks["jet_algebra"] += 1

    shapes = [(1, 1, 1), (1, 2, 1), (2, 1, 2), (2, 2, 2), (1, 3, 2)]
    for case in range(30):
        triples = []
        for _ in range(1+(case % 3)):
            p, q, r = rng.choice(shapes)
            matrix = lambda x, y: [[F(rng.randint(-2, 2)) for _ in range(y)]
                                    for _ in range(x)]
            triples.append((matrix(p, q), matrix(q, r), matrix(r, p)))
        expected = sum(trace(matmul(matmul(x, y), z)) for x, y, z in triples)
        a = triangle_jets(triples)
        inv, det = inverse_and_det(a)
        assert det.coef[7] == 2*expected
        assert det.log_without_constant().coef[7] == 2*expected
        assert det.inverse_sqrt_at_one().coef[7] == -expected
        assert trace(inv).coef[7] == -6*expected
        checks["triangle_coefficients"] += 1
        if len(a) <= 5:
            assert permutation_det(a) == det
            checks["independent_leibniz"] += 1

    # Nonzero Gram base point; 1+t^2 is a rational square for these t values.
    for case in range(32):
        k = 1+(case % 3)
        p = k+(case % 4)
        t, sqrt_c = [(F(3, 4), F(5, 4)), (F(5, 12), F(13, 12))][case % 2]
        c = 1+t*t
        matrix = lambda m, n: [[F(rng.randint(-2, 2)) for _ in range(n)]
                               for _ in range(m)]
        u, v, w = matrix(p, k), matrix(p, k), matrix(k, k)
        expected = trace(matmul(matmul(transpose(u), v), transpose(w)))
        g = gram_jets(u, v, w, t, extra_column=(case % 2 == 1))
        inv, det = inverse_and_det(g)
        assert det.coef[0] == c**k
        assert det.coef[7] == -2*t*c**(k-1)*expected
        assert det.log_without_constant().coef[7] == -2*t/c*expected
        normalized_sqrt = (det/(c**k)).inverse_sqrt_at_one() * (sqrt_c**(-k))
        assert normalized_sqrt.coef[7] == t/c*sqrt_c**(-k)*expected
        assert trace(inv).coef[7] == 2*t*(2+t*t)/(c*c)*expected
        s = subtract(g, eye(len(g), Jet))
        assert trace(matmul(s, s)).coef[7] == 4*t*expected
        checks["gram_coefficients"] += 1
    for j in range(101):
        rho = F(j, 100)
        g = 1+rho+rho*rho/4
        assert g-F(9, 4)*rho == (1-rho)*(4-rho)/4 >= 0
        assert 1+rho <= g <= 1+2*rho
        checks["gram_exponent_inequalities"] += 1

    for n in range(2, 17):
        for b in sorted({1, min(2, n-1), max(1, n//2), n-1}):
            for _ in range(2):
                a = eye(n)
                for i in range(n):
                    for j in range(i+1, min(n, i+b+1)):
                        # Strict diagonal dominance gives eigenvalues in (3/4,5/4).
                        a[i][j] = a[j][i] = F(rng.randint(-3, 3), 32*b)
                inv, direct_det = inverse_and_det(a)
                det, diagonal_blocks, ranges = block_ldl_statistics(a, b)
                assert det == direct_det == bareiss_det(a)
                for block, indices in zip(diagonal_blocks, ranges):
                    assert block == [[inv[i][j] for j in indices] for i in indices]
                assert sum(trace(block) for block in diagonal_blocks) == trace(inv)
                checks["block_elimination"] += 1

    for n in range(3, 251):
        for b in range(2, n):
            d = (b+1)//3
            q = n//(3*d)
            assert 3*d-1 <= b
            assert 4*d >= b
            assert 6*d*q >= n
            assert 3*d*q <= n
            checks["bandwidth_floor_bounds"] += 1

    # b=1 is special: no triangles, but determinant and trace inverse vary.
    for x in [F(0), F(1, 8), F(-1, 5)]:
        inv, det = inverse_and_det([[F(1), x], [x, F(1)]])
        assert det == 1-x*x
        assert trace(inv) == 2/(1-x*x)
        checks["edge_cases"] += 1
    # A spectral cubic really can vanish on a triangle-free pattern.
    h = [[F(0), F(2), F(0)], [F(2), F(0), F(3)], [F(0), F(3), F(0)]]
    assert trace(matmul(matmul(h, h), h)) == 0
    checks["edge_cases"] += 1
    report = {
        "status": "PASS", "seed": 20261201, "arithmetic": "exact rational",
        "checks": checks, "total_cases": sum(checks.values()),
        "scope": "Checks finite reduction identities and block recurrences; does not implement or verify omega=9/4, and is not a formal proof."
    }
    print(json.dumps(report, indent=2))
    Path(__file__).resolve().parents[1].joinpath("verification.json").write_text(
        json.dumps(report, indent=2)+"\n")


if __name__ == "__main__":
    main()
