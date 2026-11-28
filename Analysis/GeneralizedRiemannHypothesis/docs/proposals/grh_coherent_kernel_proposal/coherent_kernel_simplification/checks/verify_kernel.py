#!/usr/bin/env python3
"""Reproducible convention checks for the proposed oscillator kernel.

This is supporting evidence, not a Lean proof or a numerical verification of GRH.
Exact tests use SymPy rational complex arithmetic. The quadrature test independently
evaluates the original realWeil integral, using a Gaussian change of variables.
Run: python3 checks/verify_kernel.py --output checks/verification.json
"""
from __future__ import annotations

import argparse
import functools
import itertools
import json
import math
import platform
from pathlib import Path

import numpy as np
import sympy as s
from numpy.polynomial.hermite import hermgauss

I = s.I


def zero(a):
    if isinstance(a, s.MatrixBase):
        return all(s.cancel(x) == 0 for x in a)
    return s.cancel(s.expand(a)) == 0


def house(v):
    v = s.Matrix(v)
    return s.eye(len(v)) - 2 * v * v.H / (v.H * v)[0]


def examples():
    b11 = s.Matrix([[s.Rational(5, 3), s.Rational(4, 3)],
                    [s.Rational(4, 3), s.Rational(5, 3)]])
    phase = s.diag(I, (3 + 4 * I) / 5) * b11 * s.diag((5 + 12 * I) / 13, -I)
    b21 = s.eye(3)
    b21[0, 0] = b21[2, 2] = s.Rational(5, 3)
    b21[0, 2] = b21[2, 0] = s.Rational(4, 3)
    g21 = s.diag(house([1, 2 + I]), I) * b21 * s.diag(house([2, 1 - I]), (3 + 4 * I) / 5)
    b22 = s.zeros(4)
    for j, (c, h) in enumerate([(s.Rational(5, 3), s.Rational(4, 3)),
                                (s.Rational(13, 5), s.Rational(12, 5))]):
        b22[j, j] = b22[2 + j, 2 + j] = c
        b22[j, 2 + j] = b22[2 + j, j] = h
    g22 = s.diag(house([1, 2 + I]), house([2, 1 + I])) * b22 * s.diag(
        house([1, 1 - 2 * I]), I * house([1, 3 + I]))
    label22 = s.diag(I, (3 + 4 * I) / 5, -I, (5 + 12 * I) / 13) * b22
    return [("real_U11", 1, 1, b11), ("phased_U11", 1, 1, phase),
            ("mixed_U21", 2, 1, g21), ("mixed_U22", 2, 2, g22),
            ("labelled_U22", 2, 2, label22),
            ("positive_compact", 2, 0, I * house([1, 2 + I])),
            ("negative_compact", 0, 2, house([1, 2 - I]) * s.diag(I, (3 + 4 * I) / 5))]


def blocks(g, p, q):
    A, B, C, D = g[:p, :p], g[:p, p:], g[p:, :p], g[p:, p:]
    Di = D.inv() if q else s.zeros(0)
    return A, B, C, D, B * Di, Di * C, A - B * Di * C, Di


def exponents(n, degree):
    return [a for a in itertools.product(range(degree + 1), repeat=n) if sum(a) <= degree]


def monomial(z, alpha):
    return s.prod(x ** a for x, a in zip(z, alpha))


def normal_contract(P, z, p, T):
    result, term = P, P
    for r in range(1, s.Poly(P, *z).total_degree() // 2 + 1):
        term = s.expand(-sum(T[i, j] * s.diff(term, z[p + i], z[j])
                            for i in range(T.rows) for j in range(T.cols)) / r)
        result += term
    return s.expand(result)


def pairing(Q, P, z):
    pp = s.Poly(P, *z)
    return s.expand(sum(s.prod(math.factorial(k) for k in a) * s.conjugate(c) * pp.coeff_monomial(a)
                        for a, c in s.Poly(Q, *z).terms()))


def exact_checks():
    counts = {"unitary_matrices": 0, "block_identities": 0,
              "gaussian_moment_monomials": 0, "harmonic_coefficients": 0,
              "lie_operator_basis_cases": 0}
    for name, p, q, g in examples():
        n = p + q
        J = s.diag(*([1] * p + [-1] * q))
        assert zero(g.H * J * g - J), name
        counts["unitary_matrices"] += 1
        A, B, C, D, R, T, S, Di = blocks(g, p, q)
        H = (s.eye(n) + g.H * g) / 2
        U = s.eye(p).row_join(s.zeros(p, q)).col_join(C.row_join(D))
        Hi = H.inv()
        checks = [H - U.H * U, H.det() - s.conjugate(D.det()) * D.det(),
                  A.H * S - s.eye(p), s.eye(q) - R.H * R - Di.H * Di]
        z = s.Matrix(s.symbols(f"z0:{n}"))
        w = s.Matrix(s.symbols(f"w0:{n}"))
        zp, zn, wp, wn = z[:p, :], z[p:, :], w[:p, :], w[p:, :]
        a = (A.T * zp).col_join(wn + B.T * zp)
        b = (wp + C.H * zn).col_join(D.H * zn)
        claimed = (zp.T * R * zn + zp.T * S * wp + wn.T * Di * zn - wn.T * T * wp)[0]
        checks += [(a.T * Hi * b)[0] - claimed]
        for c in checks:
            assert zero(c), name
            counts["block_identities"] += 1

        # Compare finite normal ordering against an independent Wick recursion
        # whose means and covariance are obtained from the original H, a, b.
        point = s.Matrix([s.Rational(k + 1, 5) + I * s.Rational(2 - k, 7) for k in range(n)])
        az = a.subs(dict(zip(list(z) + list(w), list(point) + [0] * n)))
        bz = b.subs(dict(zip(list(z) + list(w), list(point) + [0] * n)))
        mean_y, mean_bar = Hi * bz, Hi.T * az

        @functools.lru_cache(None)
        def wick(types):
            if not types:
                return s.Integer(1)
            first, rest = types[0], types[1:]
            bar, j = first
            ans = (mean_bar[j] if bar else mean_y[j]) * wick(rest)
            for k, (bar2, j2) in enumerate(rest):
                if bar != bar2:
                    cov = Hi[j2, j] if bar else Hi[j, j2]
                    ans += cov * wick(rest[:k] + rest[k + 1:])
            return s.cancel(ans)

        subst_value = (S.T * point[:p, :]).col_join(Di * point[p:, :])
        for alpha in exponents(n, 3):
            types = tuple((j < p, j) for j, deg in enumerate(alpha) for _ in range(deg))
            old = wick(types)
            contracted = normal_contract(monomial(z, alpha), list(z), p, T)
            new = contracted.subs(dict(zip(z, subst_value)), simultaneous=True)
            assert zero(old - new), (name, alpha)
            counts["gaussian_moment_monomials"] += 1

        if name in ["mixed_U22", "labelled_U22"]:
            labels = [0, 0, 0, 0] if name == "mixed_U22" else [0, 1, 0, 1]
            aa = [alpha for alpha in exponents(n, 3) if all(
                not (alpha[j] and alpha[p + k])
                for j in range(p) for k in range(q) if labels[j] == labels[p + k])]
            quad = (zp.T * R * zn)[0]
            jet = 1 + quad  # output probes have degree <=3
            L = s.diag(A, s.conjugate(D))
            subst_q = L.inv().T * z
            subst_p = (S.T * zp).col_join(Di * zn)
            polys = [(1 + I * ((k % 3) - 1)) * monomial(z, alpha) for k, alpha in enumerate(aa)]
            qsubs = [s.expand(Q.subs(dict(zip(z, subst_q)), simultaneous=True)) for Q in polys]
            for P in polys:
                output = s.expand(jet * normal_contract(P, list(z), p, T).subs(
                    dict(zip(z, subst_p)), simultaneous=True))
                for Q, Qsub in zip(polys, qsubs):
                    assert zero(pairing(Q, output, z) - pairing(Qsub, P, z)), name
                    counts["harmonic_coefficients"] += 1

    # Differentiate the kernel for every matrix-unit velocity on four variables.
    # Compare its independently extracted coefficients with the source's ordered
    # definition sum Y_ab raise_a lower_b on all monomials of total degree <=4.
    p, n = 2, 4
    z, w = s.symbols("z0:4"), s.symbols("w0:4")
    zw = sum(z[j] * w[j] for j in range(n))
    jet = s.Poly(s.expand(sum(zw ** k / math.factorial(k) for k in range(5))), *w)
    t = s.Symbol("t", real=True)
    for a in range(n):
        for b in range(n):
            # Differentiate the actual block kernel expression, including its
            # determinant prefactor. I+t E_ab is a complexified matrix curve,
            # not in general a U(p,q) curve; the rational formula extends near I.
            gt = s.eye(n)
            gt[a, b] += t
            _, _, _, Dt, Rt, Tt, St, Dit = blocks(gt, p, n-p)
            zp, zn = s.Matrix(z[:p]), s.Matrix(z[p:])
            wp, wn = s.Matrix(w[:p]), s.Matrix(w[p:])
            exponent_t = (zp.T * Rt * zn + zp.T * St * wp +
                          wn.T * Dit * zn - wn.T * Tt * wp)[0]
            phi = s.expand(s.diff(exponent_t, t).subs(t, 0) - s.diff(Dt.det(), t).subs(t, 0))
            derived = s.Poly(s.expand(phi * jet.as_expr()), *w)
            for alpha in exponents(n, 4):
                P = monomial(z, alpha)
                coeff = s.prod(math.factorial(k) for k in alpha) * derived.coeff_monomial(alpha)
                lower = s.diff(P, z[b]) if b < p else z[b] * P
                ordered = z[a] * lower if a < p else -s.diff(lower, z[a])
                assert zero(coeff - ordered), (a, b, alpha)
                counts["lie_operator_basis_cases"] += 1

    # Negative control: harmonicity is necessary. U(1,1), c=5/3,s=4/3,
    # P=Q=z+ z- gives (1-s^2)/c^3, not 1/c^3.
    c, h = s.Rational(5, 3), s.Rational(4, 3)
    zz = s.symbols("x0:2")
    P = zz[0] * zz[1]
    contracted = normal_contract(P, zz, 1, s.Matrix([[h/c]]))
    output = s.expand((1 + (h/c) * zz[0] * zz[1]) * contracted.subs(
        {zz[0]: zz[0]/c, zz[1]: zz[1]/c}, simultaneous=True))
    actual = s.cancel(pairing(P, output, zz) / c)
    invalid = s.cancel(pairing(P/c**2, P, zz) / c)
    assert actual == -s.Rational(21, 125) and invalid == s.Rational(27, 125)
    assert actual != invalid
    return {"status": "passed", "counts": counts,
            "negative_control": {"actual": str(actual), "invalid_without_harmonicity": str(invalid)},
            "scope": "Finite exact algebraic identities and convention tests; not a Lean or GRH verification."}


def quadrature_checks():
    _, p, q, exactg = examples()[1]
    g = np.array(exactg, dtype=complex)
    A, B, C, D = g[:1, :1], g[:1, 1:], g[1:, :1], g[1:, 1:]
    U = np.block([[np.eye(1), np.zeros((1, 1))], [C, D]])
    Ui = np.linalg.inv(U)
    x = np.array([0.21 + 0.13j, -0.17 + 0.09j])
    z = np.array([np.conj(x[0]), x[1]])
    R, T, S, Di = B / D[0, 0], C / D[0, 0], A - B @ C / D[0, 0], 1 / D[0, 0]
    u = np.array([S[0, 0] * z[0], Di * z[1]])
    baseline = np.exp(-(abs(x) ** 2).sum() / 2 + z[0] * R[0, 0] * z[1]) / D[0, 0]
    polynomials = [(0, 0), (1, 0), (0, 2), (1, 1), (3, 1), (2, 2)]
    expected = []
    for a, b in polynomials:
        val = sum((-T[0, 0]) ** k / math.factorial(k) *
                  math.factorial(a) / math.factorial(a-k) * math.factorial(b) / math.factorial(b-k) *
                  u[0] ** (a-k) * u[1] ** (b-k) for k in range(min(a, b) + 1))
        expected.append(baseline * val)
    errors = []
    for order in (8, 12, 18):
        nodes, weights = hermgauss(order)
        grids = np.meshgrid(*([nodes] * 4), indexing="ij")
        ugrid = np.vstack([(grids[0] + 1j * grids[1]).ravel(),
                           (grids[2] + 1j * grids[3]).ravel()])
        weightgrids = np.meshgrid(*([weights] * 4), indexing="ij")
        weight = np.prod(np.array(weightgrids), axis=0).ravel() / np.pi ** 2
        y = Ui @ ugrid
        gy = g @ y
        zetay = np.vstack([np.conj(y[0]), y[1]])
        zetagy = np.vstack([np.conj(gy[0]), gy[1]])
        # Direct original action integral, with the Gaussian weight supplied by
        # Hermite quadrature. The cross term is exactly beta_mul_realVac.
        linear = np.conj(zetagy).T @ z
        prefactor = np.conj(D[0, 0]) / abs(np.linalg.det(U)) ** 2 * np.exp(-(abs(x) ** 2).sum() / 2)
        values = [prefactor * np.sum(weight * np.exp(linear) * zetay[0] ** a * zetay[1] ** b)
                  for a, b in polynomials]
        err = max(abs(a - b) for a, b in zip(values, expected))
        errors.append({"hermite_order_per_real_coordinate": order, "max_absolute_error": float(err)})
    assert errors[-1]["max_absolute_error"] < 1e-10
    return {"status": "passed", "polynomials": len(polynomials), "errors": errors,
            "scope": "Floating-point sanity check of the original integral; no certified error bound."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("checks/verification.json"))
    args = parser.parse_args()
    result = {"python": platform.python_version(), "sympy": s.__version__, "numpy": np.__version__,
              "exact": exact_checks(), "quadrature": quadrature_checks()}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
