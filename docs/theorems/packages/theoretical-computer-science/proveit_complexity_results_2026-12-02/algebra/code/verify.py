#!/usr/bin/env python3
"""Exact identities and finite checks for square-zero algebra complexity.

These checks validate new scalar identities and the algebraic reduction. They
do not verify the imported tensor-spectrum or matrix-exponent theorems.
Run: python test_frontier.py --output verification_results.json
Requires Python 3 and SymPy.
"""
from __future__ import annotations

import argparse
import json
import math
import random
from pathlib import Path

import sympy as sp


def exact_identities():
    a, c, t, q, x, y = sp.symbols("a c t q x y", real=True)
    alpha = [t * (1 + t) / 2, (1 - t * t) / 2, (1 - t * t) / 2]
    eta = 1 / sum(1 / x for x in alpha)
    A = 4 * (t + t * t) / 9
    B = 1 - t * t
    psi = 1 + 4 * q * q / (9 * (9 - 4 * q))
    objective = q * A + B
    opt = 2 * q / (9 - 4 * q)
    identities = {
        "spectral_curve_harmonic_term": eta - t * (1 - t) / 2,
        "symmetrized_price_region": x + y - x*y/(y+4*x) - (y+2*x)**2/(y+4*x),
        "boundary_parameterization": ((1-t*t)+2*alpha[0])**2 - ((1-t*t)+4*alpha[0]),
        "spectral_curve_normalization": sum(alpha) - eta - 1,
        "spectral_profile_exponents": (2 * alpha[0] + alpha[1] + alpha[2]) * a
        + (alpha[1] + alpha[2]) * c - ((1 + t) * a + (1 - t * t) * c),
        "quotient_radical_reparameterization": A * sp.Rational(9, 4) * a
        + B * (a + c) - ((1 + t) * a + (1 - t * t) * c),
        "holder_exponent_sum": A + B - (1 + t * (4 - 5 * t) / 9),
        "frontier_stationarity": sp.diff(objective, t).subs(t, opt),
        "frontier_value": objective.subs(t, opt) - psi,
        "frontier_covers_quotient": psi - q
        - 40 * (q - sp.Rational(9, 8)) * (q - sp.Rational(9, 5)) / (81 - 36 * q),
        "quadratic_grid_loss": (a + c + a * a / (4 * c))
        - ((1 + t) * a + (1 - t * t) * c) - c * (t - a / (2 * c)) ** 2,
        "49_over_45": psi.subs(q, 1) - sp.Rational(49, 45),
        "sharp_example_in_n": (4 + 5 + sp.Rational(16, 20)) - sp.Rational(49, 5),
    }
    results = {}
    for name, expression in identities.items():
        residual = sp.factor(sp.cancel(expression))
        assert residual == 0, (name, residual)
        results[name] = "PASS"
    results["frontier_samples"] = [
        {"q": str(x), "optimizer": str(opt.subs(q, x)), "Psi": str(psi.subs(q, x))}
        for x in [0, sp.Rational(1, 2), 1, sp.Rational(9, 8)]
    ]
    return results


def log_weight(d: int, r: int) -> float:
    """ln(w(d,r)); an empty batch has no cost and returns -infinity."""
    if r == 0:
        return -math.inf
    a, c = math.log(d), math.log(r)
    if c <= a / 2:
        return 2 * a
    return a + c + a * a / (4 * c)


def logsumexp(values):
    values = list(values)
    if not values:
        return -math.inf
    z = max(values)
    return z + math.log(sum(math.exp(x - z) for x in values))


def finite_profile_checks(rng):
    """Numerical consistency checks, not proofs of analytic inequalities."""
    count = 0
    max_grid_loss = 0.0
    max_holder_ratio = 0.0
    for _ in range(150):
        profiles = [(rng.randint(1, 500), rng.randint(1, 2000)) for _ in range(rng.randint(1, 16))]
        D = max(2, sum(d * d + d * r for d, r in profiles))
        subdivisions = max(1, math.ceil(math.sqrt(math.log(D))))
        grid = [j / subdivisions for j in range(subdivisions + 1)]
        total_log = logsumexp(log_weight(d, r) for d, r in profiles)
        batch_grid = max(
            logsumexp((1 + t) * math.log(d) + (1 - t * t) * math.log(r) for d, r in profiles)
            for t in grid
        )
        # Individual maximizers are endpoints or quadratic vertices. The mesh
        # loses at most one in the logarithm, giving the sharpened sqrt(log D)
        # grid estimate after summing over grid points.
        assert total_log <= 1 + math.log(len(grid)) + batch_grid + 1e-11
        for d, r in profiles:
            a, c = math.log(d), math.log(r)
            tg = max((1 + t) * a + (1 - t * t) * c for t in grid)
            loss = log_weight(d, r) - tg
            assert loss <= 1 + 1e-11
            assert loss >= -1e-11
            max_grid_loss = max(max_grid_loss, loss)
        x = [rng.random() for _ in profiles]
        y = [rng.random() for _ in profiles]
        sx, sy = sum(x), sum(y)
        x, y = [v / sx for v in x], [v / sy for v in y]
        t = rng.random() / 2
        A, B = 4 * (t + t * t) / 9, 1 - t * t
        value = sum(u ** A * v ** B for u, v in zip(x, y))
        assert value <= 1 + 1e-12
        max_holder_ratio = max(max_holder_ratio, value)
        count += 1
    return {
        "random_batches": count,
        "sqrt_log_grid_checks": "PASS",
        "holder_checks": "PASS",
        "maximum_individual_log_grid_loss": max_grid_loss,
        "maximum_normalized_holder_sum": max_holder_ratio,
    }


def zero(rows, cols):
    return [[0] * cols for _ in range(rows)]


def add(A, B, p):
    return [[(a + b) % p for a, b in zip(x, y)] for x, y in zip(A, B)]


def mm(A, B, p):
    rows, inner, cols = len(A), len(B), len(B[0])
    assert len(A[0]) == inner
    return [[sum(A[i][k] * B[k][j] for k in range(inner)) % p for j in range(cols)] for i in range(rows)]


def matrix_inverse(A, p):
    n = len(A)
    work = [[x % p for x in row] + [int(i == j) for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        pivot = next((i for i in range(col, n) if work[i][col] % p), None)
        if pivot is None:
            raise ValueError("singular matrix")
        work[col], work[pivot] = work[pivot], work[col]
        scale = pow(work[col][col], -1, p)
        work[col] = [x * scale % p for x in work[col]]
        for row in range(n):
            if row != col:
                coefficient = work[row][col]
                work[row] = [(x - coefficient * y) % p for x, y in zip(work[row], work[col])]
    return [row[n:] for row in work]


def inversion_checks(ds, keys, p, rng):
    # Construct a unit with arbitrary invertible semisimple blocks.
    S, inverses = [], []
    for d in ds:
        while True:
            A = [[rng.randrange(p) for _ in range(d)] for _ in range(d)]
            try:
                inv = matrix_inverse(A, p)
            except ValueError:
                continue
            S.append(A)
            inverses.append(inv)
            break
    _, J = random_element(ds, keys, p, rng)
    inv_J = {}
    for key in keys:
        block = mm(mm(inverses[key[0]], J[key], p), inverses[key[1]], p)
        inv_J[key] = [[-x % p for x in row] for row in block]
    element, inverse = (S, J), (inverses, inv_J)
    one = identity(ds, keys)
    assert product_direct(element, inverse, ds, keys, p) == one
    assert product_direct(inverse, element, ds, keys, p) == one

    # Check the simultaneous all-block Jordan-to-left-action restriction,
    # including singleton targets and characteristic two.
    Asets, Bsets, N = [], [], []
    for d in ds:
        k = d // 2
        Asets.append(list(range(k)))
        Bsets.append(list(range(d - k, d)) if d >= 2 else [0])
        Ni = zero(d, d)
        for a in Asets[-1]:
            for b in Bsets[-1]:
                Ni[a][b] = rng.randrange(p)
        assert mm(Ni, Ni, p) == zero(d, d)
        N.append(Ni)
    for key in keys:
        i, j, _ = key
        X = zero(ds[i], ds[j])
        if ds[i] >= 2:
            for a in Bsets[i]:
                for b in Bsets[j]:
                    X[a][b] = rng.randrange(p)
        NX, XN = mm(N[i], X, p), mm(X, N[j], p)
        assert XN == zero(ds[i], ds[j])
        U = [[N[i][a][b] for b in Bsets[i]] for a in Asets[i]]
        V = [[X[a][b] for b in Bsets[j]] for a in Bsets[i]]
        if ds[i] >= 2:
            expected = mm(U, V, p)
            actual = [[NX[a][b] for b in Bsets[j]] for a in Asets[i]]
            assert actual == expected


def random_element(ds, keys, p, rng):
    S = [[[rng.randrange(p) for _ in range(d)] for _ in range(d)] for d in ds]
    J = {key: [[rng.randrange(p) for _ in range(ds[key[1]])] for _ in range(ds[key[0]])] for key in keys}
    return S, J


def identity(ds, keys):
    return (
        [[[int(i == j) for j in range(d)] for i in range(d)] for d in ds],
        {key: zero(ds[key[0]], ds[key[1]]) for key in keys},
    )


def product_direct(x, y, ds, keys, p):
    a, X = x
    b, Y = y
    S = [mm(ai, bi, p) for ai, bi in zip(a, b)]
    J = {key: add(mm(a[key[0]], Y[key], p), mm(X[key], b[key[1]], p), p) for key in keys}
    return S, J


def product_batched(x, y, ds, keys, p):
    """Reference implementation of concatenate-left / stack-right reduction."""
    a, X = x
    b, Y = y
    S = [mm(ai, bi, p) for ai, bi in zip(a, b)]
    left, right = {}, {}
    for i, d in enumerate(ds):
        outgoing = [key for key in keys if key[0] == i]
        if outgoing:
            concatenated = [sum((Y[key][row] for key in outgoing), []) for row in range(d)]
            result = mm(a[i], concatenated, p)
            offset = 0
            for key in outgoing:
                width = ds[key[1]]
                left[key] = [row[offset:offset + width] for row in result]
                offset += width
        incoming = [key for key in keys if key[1] == i]
        if incoming:
            stacked = sum((X[key] for key in incoming), [])
            result = mm(stacked, b[i], p)
            offset = 0
            for key in incoming:
                height = ds[key[0]]
                right[key] = result[offset:offset + height]
                offset += height
    return S, {key: add(left[key], right[key], p) for key in keys}


def finite_algebra_checks(rng):
    count = 0
    characteristics = [2, 3, 5, 101]
    for p in characteristics:
        for _ in range(20):
            ds = [rng.randint(1, 3) for _ in range(rng.randint(1, 4))]
            keys = [(i, j, k) for i in range(len(ds)) for j in range(len(ds)) for k in range(rng.randint(0, 2))]
            x, y, z = [random_element(ds, keys, p, rng) for _ in range(3)]
            product = lambda u, v: product_direct(u, v, ds, keys, p)
            assert product(x, y) == product_batched(x, y, ds, keys, p)
            assert product(product(x, y), z) == product(x, product(y, z))
            one = identity(ds, keys)
            assert product(x, one) == product(one, x) == x
            radical_x = ([zero(d, d) for d in ds], x[1])
            radical_y = ([zero(d, d) for d in ds], y[1])
            zero_element = ([zero(d, d) for d in ds], {key: zero(ds[key[0]], ds[key[1]]) for key in keys})
            assert product(radical_x, radical_y) == zero_element
            inversion_checks(ds, keys, p, rng)
            count += 1
    return {
        "random_structural_algebras": count,
        "field_characteristics": characteristics,
        "concatenation_and_stacking": "PASS",
        "associativity": "PASS",
        "unit": "PASS",
        "radical_square_zero": "PASS",
        "two_sided_inverse_formula": "PASS",
        "jordan_left_batch_restriction": "PASS",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    rng = random.Random(20261202)
    report = {
        "scope": "Scalar symbolic identities and finite reduction checks only; imported asymptotic theorems are assumptions.",
        "seed": 20261202,
        "symbolic": exact_identities(),
        "profiles": finite_profile_checks(rng),
        "algebras": finite_algebra_checks(rng),
        "overall": "PASS",
    }
    rendered = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
