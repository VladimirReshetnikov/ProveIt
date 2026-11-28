#!/usr/bin/env python3
"""Reproducible diagnostics for the proposed modular Haar argument.

Run: python check_haar_factorization.py
Dependencies: Python 3, SymPy, NumPy. No network access is used.

Exact finite examples check signs and formulas; numerical QR checks are
regression diagnostics. Neither proves the general theorem or checks Lean.
"""

from __future__ import annotations

import itertools
import json
import platform
from pathlib import Path

import numpy as np
import sympy as sp


ROOT = Path(__file__).resolve().parent
PIN = "9728890ff07679e97537b5c8ff90a9c948f867b7"
SEED = 20261128
TOLERANCE = 2e-12


def unit(n: int, i: int, j: int) -> sp.Matrix:
    a = sp.zeros(n)
    a[i, j] = 1
    return a


def upper_basis(n: int, pattern: tuple[int, ...]) -> list[sp.Matrix]:
    """Real algebra: real diagonal and complex same-sign upper entries."""
    out = [unit(n, i, i) for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if pattern[i] == pattern[j]:
                e = unit(n, i, j)
                out.extend((e, sp.I * e))
    return out


def upper_coordinates(a: sp.Matrix, pattern: tuple[int, ...]) -> sp.Matrix:
    n = a.rows
    out = [sp.re(a[i, i]) for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if pattern[i] == pattern[j]:
                out.extend((sp.re(a[i, j]), sp.im(a[i, j])))
    return sp.Matrix(out)


def complex_algebra_basis(n: int, pattern: tuple[int, ...]) -> list[sp.Matrix]:
    out = []
    for i in range(n):
        for j in range(n):
            if pattern[i] == pattern[j]:
                e = unit(n, i, j)
                out.extend((e, sp.I * e))
    return out


def complex_algebra_coordinates(a: sp.Matrix, pattern: tuple[int, ...]) -> sp.Matrix:
    out = []
    for i in range(a.rows):
        for j in range(a.cols):
            if pattern[i] == pattern[j]:
                out.extend((sp.re(a[i, j]), sp.im(a[i, j])))
    return sp.Matrix(out)


def triangular_example(n: int, pattern: tuple[int, ...]) -> sp.Matrix:
    b = sp.zeros(n)
    for i in range(n):
        b[i, i] = sp.Rational(i + 2, i + 1)
        for j in range(i + 1, n):
            if pattern[i] == pattern[j]:
                b[i, j] = (
                    sp.Rational(2 * i + j + 1, i + j + 2)
                    + sp.I * sp.Rational(i - 2 * j - 1, i + j + 3)
                )
    return b


def chi(b: sp.Matrix, pattern: tuple[int, ...]) -> sp.Expr:
    value = sp.Integer(1)
    for i in range(b.rows):
        for j in range(i + 1, b.rows):
            if pattern[i] == pattern[j]:
                value *= (b[j, j] / b[i, i]) ** 2
    return sp.factor(value)


def skew_basis(n: int, pattern: tuple[int, ...]) -> list[sp.Matrix]:
    """Rational standard skew basis, deliberately avoiding sqrt(2)."""
    out = [sp.I * unit(n, i, i) for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if pattern[i] == pattern[j]:
                out.extend((unit(n, i, j) - unit(n, j, i),
                            sp.I * (unit(n, i, j) + unit(n, j, i))))
    return out


def projected_skew_coordinates(
    a: sp.Matrix, signature: tuple[int, ...], pattern: tuple[int, ...]
) -> sp.Matrix:
    """Coordinates of P_J(a)=J*S along upper-real-diagonal complement.

    P_J(a) has the same lower entries and imaginary diagonal as a.
    Return the coefficients of S in skew_basis, where J=diag(signature).
    """
    n = a.rows
    out = [signature[i] * sp.im(a[i, i]) for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if pattern[i] == pattern[j]:
                out.extend((-signature[j] * sp.re(a[j, i]),
                            signature[j] * sp.im(a[j, i])))
    return sp.Matrix(out)


def patterns(n: int) -> list[tuple[int, ...]]:
    # Representatives include a noncontiguous Levi as soon as n >= 3.
    candidates = [tuple([1] * n), tuple(1 if i % 2 == 0 else -1 for i in range(n)),
                  tuple(1 if i < (n + 1) // 2 else -1 for i in range(n))]
    return list(dict.fromkeys(candidates))


def exact_checks() -> dict:
    multiplication, addition, projection = [], [], []
    for n in range(1, 5):
        for pattern in patterns(n):
            b = triangular_example(n, pattern)
            basis = upper_basis(n, pattern)
            left = sp.Matrix.hstack(*(upper_coordinates(b * e, pattern) for e in basis))
            right = sp.Matrix.hstack(*(upper_coordinates(e * b, pattern) for e in basis))
            det_left, det_right = sp.factor(left.det()), sp.factor(right.det())
            expected = chi(b, pattern)
            assert sp.cancel(det_right / det_left - expected) == 0
            assert sp.cancel(det_left / det_right - 1 / expected) == 0

            # Bi-Haar diagnostic for the full fixed complex matrix algebra.
            abasis = complex_algebra_basis(n, pattern)
            aleft = sp.Matrix.hstack(*(complex_algebra_coordinates(b * e, pattern)
                                     for e in abasis))
            aright = sp.Matrix.hstack(*(complex_algebra_coordinates(e * b, pattern)
                                      for e in abasis))
            det_aleft, det_aright = sp.factor(aleft.det()), sp.factor(aright.det())
            assert det_aleft == det_aright
            multiplication.append({
                "n": n, "pattern": pattern, "real_upper_dimension": len(basis),
                "b_entries": [[str(b[i, j]) for j in range(n)] for i in range(n)],
                "det_left_upper": str(det_left), "det_right_upper": str(det_right),
                "chi": str(expected), "det_Ad_upper": str(sp.factor(det_left / det_right)),
                "det_left_full_algebra": str(det_aleft),
                "det_right_full_algebra": str(det_aright),
            })

            # Projection after Ad_b, with several source and target signatures.
            sigs = list(dict.fromkeys([tuple([1] * n),
                                      tuple(1 if i % 2 == 0 else -1 for i in range(n))]))
            binv = b.inv()
            sbasis = skew_basis(n, pattern)
            for target, source in itertools.product(sigs, repeat=2):
                js = sp.diag(*source)
                columns = [projected_skew_coordinates(b * js * e * binv, target, pattern)
                           for e in sbasis]
                det = sp.factor(sp.Matrix.hstack(*columns).det())
                assert abs(det) == expected
                projection.append({"n": n, "pattern": pattern, "target": target,
                                   "source": source, "det": str(det), "chi": str(expected)})

        # Every signature through rank 4. Use the full matrix algebra here.
        pattern = tuple([1] * n)
        sbasis, tbasis = skew_basis(n, pattern), upper_basis(n, pattern)
        baseline = None
        for signature in itertools.product((-1, 1), repeat=n):
            j = sp.diag(*signature)
            columns = [complex_algebra_coordinates(j * s, pattern) for s in sbasis]
            columns += [complex_algebra_coordinates(t, pattern) for t in tbasis]
            det = sp.factor(sp.Matrix.hstack(*columns).det())
            baseline = abs(det) if baseline is None else baseline
            assert abs(det) == baseline and baseline != 0
            addition.append({"n": n, "signature": signature, "det": str(det),
                             "abs_det": str(abs(det))})

    u = sp.symbols("u", real=True)
    correct = sp.integrate(4 / (1 + 3 * u) ** 2, (u, 0, 1))
    wrong = sp.integrate((1 + 3 * u) ** 2 / 4, (u, 0, 1))
    assert correct == 1 and wrong == sp.Rational(7, 4)
    return {"multiplication": multiplication, "tangent_addition": addition,
            "projected_adjoint": projection,
            "compact_rank_two": {"correct_integral": str(correct),
                                 "inverse_character_integral": str(wrong)}}


def positive_qr(a: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    q, r = np.linalg.qr(a)
    d = np.diag(r)
    assert np.all(np.abs(d) > 0)
    phases = d / np.abs(d)
    return q * phases[np.newaxis, :], phases.conj()[:, np.newaxis] * r


def relative_frobenius(a: np.ndarray, reference: np.ndarray) -> float:
    return float(np.linalg.norm(a, "fro") / max(1.0, np.linalg.norm(reference, "fro")))


def qr_checks() -> dict:
    rng = np.random.default_rng(SEED)
    cases = []
    for n in range(2, 9):
        sign = np.array([1 if i % 2 == 0 else -1 for i in range(n)])
        j = np.diag(sign)
        a = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)) + 3 * n * np.eye(n)
        fixed = np.where(sign[:, None] == sign[None, :], a, 0)
        q, r = positive_qr(fixed)
        q0, r0 = positive_qr(a)
        qt, rt = positive_qr(j @ a @ j)
        errors = {
            "fixed_reconstruction": relative_frobenius(q @ r - fixed, fixed),
            "fixed_unitarity": relative_frobenius(q.conj().T @ q - np.eye(n), np.eye(n)),
            "fixed_q_commutator": relative_frobenius(j @ q @ j - q, q),
            "fixed_r_commutator": relative_frobenius(j @ r @ j - r, r),
            "general_q_equivariance": relative_frobenius(qt - j @ q0 @ j, q0),
            "general_r_equivariance": relative_frobenius(rt - j @ r0 @ j, r0),
            "diagonal_imaginary": float(np.max(np.abs(np.imag(np.diag(r))))),
            "lower_triangle": relative_frobenius(np.tril(r, -1), r),
        }
        assert np.min(np.real(np.diag(r))) > 0
        assert max(errors.values()) <= TOLERANCE
        cases.append({"n": n, "signature": sign.tolist(), "errors": errors,
                      "min_positive_diagonal": float(np.min(np.real(np.diag(r))))})
    return {"seed": SEED, "tolerance": TOLERANCE,
            "norm": "Frobenius norm divided by max(1, norm(reference)); imaginary diagonal uses max abs",
            "cases": cases,
            "maximum_recorded_error": max(max(c["errors"].values()) for c in cases)}


def main() -> None:
    result = {
        "status": "PASS",
        "scope": "Finite diagnostics only; not a proof, Lean build, or RH/GRH validation.",
        "source_pin": PIN,
        "versions": {"python": platform.python_version(), "sympy": sp.__version__,
                     "numpy": np.__version__},
        "exact": exact_checks(), "numerical_qr": qr_checks(),
    }
    (ROOT / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    lines = [
        "MODULAR HAAR DIAGNOSTIC CHECKS: PASS",
        "Source pin: " + PIN,
        "Scope: finite formula diagnostics; not a general proof or Lean build.",
        "Versions: " + json.dumps(result["versions"]),
        "",
        f"Exact upper-algebra left/right determinant cases: {len(result['exact']['multiplication'])}",
        "Ranks 1-4; includes full upper triangular and same-sign sparse algebras.",
        "Verified det(R_b)/det(L_b)=chi; det(Ad_b)=chi^{-1}.",
        "Verified det(L_b)=det(R_b) on each full same-sign complex algebra.",
        f"Exact tangent-addition signatures: {len(result['exact']['tangent_addition'])}",
        "All signatures at ranks 1-4 have equal nonzero absolute determinant.",
        "The rational skew basis is intentionally different from the source's",
        "sqrt(2)-normalized basis; the comparison uses the same basis for every J.",
        f"Exact projected-adjoint cases: {len(result['exact']['projected_adjoint'])}",
        "Verified |det(P_J Ad_b on J' skew)|=chi, including sparse Levi variants.",
        "",
        "Compact rank-2 negative control, x=diag(2,1), u uniform on [0,1]:",
        "  integral 4/(1+3u)^2 du = 1",
        "  integral (1+3u)^2/4 du = 7/4 (wrong inverse character)",
        "",
        f"Numerical positive-QR cases: {len(result['numerical_qr']['cases'])}, ranks 2-8",
        f"Deterministic NumPy seed: {SEED}",
        f"Tolerance: {TOLERANCE:.3e}",
        "Error norm: " + result["numerical_qr"]["norm"],
        f"Maximum error: {result['numerical_qr']['maximum_recorded_error']:.6e}",
        "Checked reconstruction, unitarity, fixed-Levi factors, positive diagonal,",
        "triangularity, and QR equivariance on general matrices under g -> JgJ.",
        "",
        "Detailed inputs, signatures, exact determinants, and errors: results.json",
    ]
    (ROOT / "results.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
