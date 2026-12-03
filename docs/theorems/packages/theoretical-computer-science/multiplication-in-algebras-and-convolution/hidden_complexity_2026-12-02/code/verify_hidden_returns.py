#!/usr/bin/env python3
"""Exact rational checks for the orthogonal-transport return construction.

The checks illustrate the identities; they do not prove the asymptotic
complexity lower bound. Requires SymPy. All matrix equalities are exact.
"""
from __future__ import annotations

import json
import math

import sympy as sp


def lift(o: sp.Matrix) -> sp.Matrix:
    eye = sp.eye(o.rows)
    return (eye + o).row_join(eye - o).col_join(
        (eye - o).row_join(eye + o)
    ) / 2


def cayley(k: sp.Matrix) -> sp.Matrix:
    assert k.T == -k
    eye = sp.eye(k.rows)
    o = (eye + k) * (eye - k).inv()
    assert o.T * o == eye
    return o


def skew_blocks(x: sp.Matrix, y: sp.Matrix, z: sp.Matrix):
    n = x.rows
    zero = sp.zeros(n)
    kx = sp.BlockMatrix([[zero, x, zero], [-x.T, zero, zero], [zero, zero, zero]]).as_explicit()
    ky = sp.BlockMatrix([[zero, zero, zero], [zero, zero, y], [zero, -y.T, zero]]).as_explicit()
    kz = sp.BlockMatrix([[zero, zero, -z.T], [zero, zero, zero], [z, zero, zero]]).as_explicit()
    assert sp.trace(kx * ky * kz) == sp.trace(x * y * z)
    return kx, ky, kz


def build(g: int, os: list[sp.Matrix], rho: sp.Rational):
    assert g >= 3 and len(os) == 3
    d = os[0].rows
    fiber = 2 * d
    size = g * fiber
    vs = [lift(o) for o in os] + [sp.eye(fiber)] * (g - 3)
    a = sp.zeros(size)
    for j, v in enumerate(vs):
        k = (j + 1) % g
        a[j * fiber:(j + 1) * fiber, k * fiber:(k + 1) * fiber] = v
        a[k * fiber:(k + 1) * fiber, j * fiber:(j + 1) * fiber] = v.T
    b = a / 2
    delta = rho / size
    uniform = sp.ones(size) / size
    p = (1 - delta) * uniform + delta * b
    return p, b, delta


def check_case(g: int, os: list[sp.Matrix], direct: bool):
    rho = sp.Rational(1, 3)
    p, b, delta = build(g, os, rho)
    size = p.rows
    d = os[0].rows
    assert p == p.T
    assert p * sp.ones(size, 1) == sp.ones(size, 1)
    assert all(value > 0 for value in p)
    assert all(abs(value - sp.Rational(1, size)) <= rho / size for value in p)
    bp = sp.eye(size)
    pp = sp.eye(size)
    uniform = sp.ones(size) / size
    checked = []
    for t in range(1, g + 1):
        bp = bp * b
        formula_power = uniform + delta ** t * (bp - uniform)
        if direct:
            pp = pp * p
            assert pp == formula_power
        if t < g:
            bt = math.comb(t, t // 2) if t % 2 == 0 else 0
            expected = sp.Rational(1, size) + delta ** t * (
                sp.Rational(bt, 2 ** t) - sp.Rational(1, size)
            )
            assert all(formula_power[i, i] == expected for i in range(size))
            checked.append(t)
    trace_product = sp.trace(os[0] * os[1] * os[2])
    bg = math.comb(g, g // 2) if g % 2 == 0 else 0
    expected_average = sp.Rational(1, size) + delta ** g * (
        (bg + 1 + trace_product / d) / 2 ** g - sp.Rational(1, size)
    )
    actual_average = sp.trace(formula_power) / size
    assert actual_average == expected_average
    recovered = d * (
        2 ** g * ((actual_average - sp.Rational(1, size)) / delta ** g + sp.Rational(1, size))
        - bg - 1
    )
    assert recovered == trace_product
    return {
        "g": g,
        "h": g - 1,
        "states": size,
        "fixed_local_return_times_checked": checked,
        "direct_dense_powers_checked": direct,
        "trace_product": str(trace_product),
        "first_unrestricted_average": str(actual_average),
        "all_assertions_passed": True,
    }


def main():
    # Scalar X,Y,Z suffice to inspect all transport and stochastic identities.
    matrices = [sp.Matrix([[sp.Rational(1, 3)]]),
                sp.Matrix([[sp.Rational(-2, 5)]]),
                sp.Matrix([[sp.Rational(3, 7)]])]
    skew = skew_blocks(*matrices)
    os = [cayley(k) for k in skew]
    assert sp.trace(os[0] * os[1] * os[2]) != 3
    cases = [check_case(g, os, direct=(g <= 4)) for g in range(3, 9)]
    # A noncommuting 2x2 instance also checks the actual multiplication tensor
    # block embedding, beyond a one-dimensional commutative test.
    x = sp.Matrix([[1, 2], [-3, 1]])
    y = sp.Matrix([[2, -1], [4, 0]])
    z = sp.Matrix([[3, 1], [2, -2]])
    kx, ky, kz = skew_blocks(x, y, z)
    assert sp.trace(kx * ky * kz) == sp.trace(x * y * z)
    output = {
        "arithmetic": "exact rational SymPy matrices",
        "statement": "All fixed local returns and first-winding extraction identities passed.",
        "cases": cases,
        "noncommuting_2_by_2_trilinear_embedding": {
            "trace_XYZ": str(sp.trace(x * y * z)),
            "trace_KX_KY_KZ": str(sp.trace(kx * ky * kz)),
            "passed": True,
        },
        "limitation": "Finite examples verify formulas, not asymptotic lower bounds.",
    }
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
