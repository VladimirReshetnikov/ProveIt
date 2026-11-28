#!/usr/bin/env python3
"""Deterministic checks for the common-kernel Gaussian-moment proposal.

These are finite algebraic and scalar integral checks, not a Lean proof or a
verification of the surrounding GRH development.  Requires sympy and mpmath.
The mathematical theorem and its proof must be read separately.
"""

from __future__ import annotations

import json
import math
import random
from pathlib import Path

import mpmath as mp
import sympy as sp


def adj(a: sp.Matrix) -> sp.Matrix:
    return a.conjugate().T


def zero(a: sp.Matrix) -> bool:
    return all(sp.simplify(x) == 0 for x in a)


def boost(d: int, n: int, p: int, a: int, phase: int = 0) -> sp.Matrix:
    """A rational complex isometry of diag(I_d,-I_n)."""
    out = sp.eye(d + n)
    h = sp.I ** phase
    c, s = sp.Rational(5, 3), sp.Rational(4, 3)
    out[p, p] = c
    out[d + a, d + a] = c
    out[p, d + a] = s * h
    out[d + a, p] = s * sp.conjugate(h)
    return out


def null_projector(c: sp.Matrix) -> sp.Matrix:
    basis = c.nullspace()
    if not basis:
        return sp.zeros(c.cols)
    z = sp.Matrix.hstack(*basis)
    return (z * (adj(z) * z).inv() * adj(z)).applyfunc(sp.simplify)


def algebra_checks() -> list[dict]:
    rng = random.Random(20261127)
    result = []
    for n, s in [(1, 0), (1, 1), (1, 3), (2, 0), (2, 2), (3, 1)]:
        d = s + 1 + 3 * n
        jform = sp.diag(*([1] * d + [-1] * n))
        emb = sp.eye(d + n)[:, :d]
        g1, g2 = sp.eye(d + n), sp.eye(d + n)
        for a in range(n):
            g1 = g1 * boost(d, n, a, a, a % 4)
            g2 = g2 * boost(d, n, n + a, a, (a + 1) % 4)
        # A nonzero common constraint matrix with at most n rows.
        v = sp.Matrix(n, d, lambda _i, _j: rng.randrange(-2, 3) + sp.I * rng.randrange(-1, 2))
        a1, a2 = g1 * emb, g2 * emb
        b1, b2 = a1[d:, :], a2[d:, :]
        c = v.col_join(b1).col_join(b2)
        p = null_projector(c)
        k = d - c.rank()
        qmat = adj(a1) * a1 + adj(a2) * a2
        assert zero(adj(g1) * jform * g1 - jform)
        assert zero(adj(g2) * jform * g2 - jform)
        assert zero(adj(emb) * jform * emb - sp.eye(d))
        assert zero(adj(p) - p) and zero(p * p - p)
        assert zero(c * p)
        assert k >= s + 1
        assert zero(qmat - 2 * sp.eye(d) - 2 * (adj(b1) * b1 + adj(b2) * b2))
        assert zero(qmat * p - 2 * p)

        lam, t = sp.Rational(2, 3), sp.Rational(7, 5)
        actual_det = sp.factor((lam * sp.eye(d) + t * p).det())
        expected_det = lam ** (d - k) * (lam + t) ** k
        assert sp.simplify(actual_det - expected_det) == 0

        u = sp.Matrix(d, 1, lambda _i, _j: rng.randrange(-2, 3) + sp.I * rng.randrange(-1, 2))
        r = sp.simplify((adj(u) * p * u)[0])
        assert r.is_real and r >= 0
        if r == 0:
            # A nonzero range vector supplies a nondegenerate witness.
            u = p.columnspace()[0]
            r = sp.simplify((adj(u) * p * u)[0])
        z = r / (2 * (1 + r))
        w = (z / r) * p * u
        assert zero(v * w)
        assert sp.simplify((adj(u) * w)[0] - z) == 0
        assert sp.simplify((adj(w) * qmat * w)[0] - 2 * (adj(w) * w)[0]) == 0
        assert sp.simplify((adj(w) * qmat * w)[0]) < 1
        # The zero branch is essential: phi is infinite on ker(P).
        singular_u = adj(c)[:, 0]
        assert zero(p * singular_u)

        result.append({"n": n, "s": s, "D": d, "rank_C": c.rank(), "rank_P": k,
                       "checks": "exact rational-complex identities passed"})
    return result


def scalar_checks() -> list[dict]:
    mp.mp.dps = 60
    out = []
    for s, k, lam in [(1, 2, mp.mpf("0.25")), (2, 3, mp.mpf("1.5")),
                      (2, 6, mp.mpf("0.75")), (5, 8, mp.mpf("2.0"))]:
        # The scalar integral after applying the matrix Gaussian identity.
        got = mp.quad(lambda t: t ** (s - 1) / (lam + t) ** k, [0, 1, mp.inf])
        expected = lam ** (s - k) * mp.gamma(s) * mp.gamma(k - s) / mp.gamma(k)
        relative_error = abs(got / expected - 1)
        assert relative_error < mp.mpf("1e-50")
        assert sp.Rational(math.factorial(k-s-1), math.factorial(k-1)) <= sp.Rational(1, math.factorial(s))
        out.append({"s": s, "rank_P": k, "lambda": str(lam),
                    "relative_error": str(relative_error)})
    return out


def budget_checks() -> dict:
    n, j = sp.symbols("n j", integer=True)
    gap = sp.expand(198 * n * (j + 1) - (145 + 2 * (j + 1) * (3 * n + 1)))
    assert sp.expand(gap - ((192 * n - 2) * (j + 1) - 145)) == 0
    finite_min = min(int(gap.subs({n: a, j: b})) for a in range(1, 65) for b in range(33))
    assert finite_min == 45
    # The proof for all n>=1,j>=0 is the displayed factorization, not this grid.
    return {"source_exponent": "198*n*(j+1)",
            "gaussian_bound_exponent": "145 + 2*(j+1)*(3*n+1)",
            "exact_gap_factorization": "(192*n-2)*(j+1)-145",
            "all_parameter_lower_bound": 45,
            "finite_grid_minimum": finite_min,
            "s_zero": "handled separately by the ordinary Gaussian integral"}


def main() -> None:
    report = {"status": "passed", "algebra": algebra_checks(), "scalar_integrals": scalar_checks(),
              "budget": budget_checks(),
              "scope": "Finite checks support sign, normalization, and exponent bookkeeping; they do not replace the proof."}
    text = json.dumps(report, indent=2)
    print(text)
    if len(__import__("sys").argv) > 1:
        Path(__import__("sys").argv[1]).write_text(text + "\n")


if __name__ == "__main__":
    main()
