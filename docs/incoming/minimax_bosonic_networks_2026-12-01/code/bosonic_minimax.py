"""Numerical tools for the entropy-constrained passive-network theorem.

These routines evaluate proved finite-dimensional formulas. They do not prove
the imported entropy photon-number inequality or the infinite-dimensional result.
Natural logarithms are used. Python 3.10+, NumPy, SciPy are required.
"""
from __future__ import annotations

import itertools
import numpy as np
from scipy.optimize import brentq, minimize, LinearConstraint


def g(x):
    """Thermal entropy, with g(0)=0 and a numerically stable positive branch."""
    x = np.asarray(x, dtype=float)
    if np.any(x < -1e-12):
        raise ValueError("Photon numbers must be nonnegative")
    x = np.maximum(x, 0.0)
    out = np.zeros_like(x)
    positive = x > 0
    out[positive] = (np.log1p(x[positive])
                     + x[positive] * np.log1p(1.0 / x[positive]))
    return float(out) if out.ndim == 0 else out


def g_inverse(s: float) -> float:
    if s < 0:
        raise ValueError("Entropy must be nonnegative")
    if s == 0:
        return 0.0
    upper = 1.0
    while g(upper) < s:
        upper *= 2.0
    return brentq(lambda x: g(x) - s, 0.0, upper, xtol=1e-14)


def fourier(m: int) -> np.ndarray:
    j = np.arange(m)
    return np.exp(2j * np.pi * np.outer(j, j) / m) / np.sqrt(m)


def random_unitary(m: int, rng: np.random.Generator) -> np.ndarray:
    z = rng.normal(size=(m, m)) + 1j * rng.normal(size=(m, m))
    q, r = np.linalg.qr(z)
    d = np.diag(r)
    return q * (d / np.abs(d)).conj()[None, :]


def correlation_floor(u, photon_numbers, modes_per_port=1) -> float:
    n = np.asarray(photon_numbers, dtype=float)
    b = np.abs(np.asarray(u)) ** 2
    return float(modes_per_port * (g(b @ n).sum() - g(n).sum()))


def game_value(photon_numbers, modes_per_port=1) -> float:
    n = np.asarray(photon_numbers, dtype=float)
    return float(modes_per_port * (n.size * g(n.mean()) - g(n).sum()))


def majorized_by(y, eigenvalues, tolerance=1e-9) -> bool:
    y = np.sort(np.asarray(y, dtype=float))[::-1]
    lam = np.sort(np.asarray(eigenvalues, dtype=float))[::-1]
    return (y.size == lam.size
            and abs(y.sum() - lam.sum()) <= tolerance
            and np.all(np.cumsum(y)[:-1] <= np.cumsum(lam)[:-1] + tolerance))


def schur_horn_orthogonal(eigenvalues, target, tolerance=1e-8):
    """Construct real O with diag(O diag(eigenvalues) O.T)=target.

    Implements the induction proved in the manuscript, rather than searching
    over matrices. Floating-point error is reported by callers. The mathematical
    hypothesis is target majorized by eigenvalues.
    """
    lam = np.asarray(eigenvalues, dtype=float)
    y = np.asarray(target, dtype=float)
    if not majorized_by(y, lam, tolerance):
        raise ValueError("The target must be majorized by the eigenvalue vector")
    p = np.argsort(-lam)
    q = np.argsort(-y)

    def recurse(a, d):
        m = len(a)
        if m == 1:
            return np.ones((1, 1))
        if abs(d[0] - a[0]) <= tolerance:
            answer = np.eye(m)
            answer[1:, 1:] = recurse(a[1:], d[1:])
            return answer
        candidates = [r for r in range(m - 1)
                      if a[r] + tolerance >= d[0] >= a[r + 1] - tolerance
                      and a[r] - a[r + 1] > tolerance]
        if not candidates:
            if np.max(np.abs(a - d)) <= tolerance:
                return np.eye(m)
            raise ArithmeticError("No nondegenerate Schur-Horn interpolation pair")
        r = candidates[0]
        t = np.clip((d[0] - a[r + 1]) / (a[r] - a[r + 1]), 0.0, 1.0)
        v = np.zeros(m)
        v[r], v[r + 1] = np.sqrt(t), np.sqrt(1 - t)
        w = np.zeros(m)
        w[r], w[r + 1] = -np.sqrt(1 - t), np.sqrt(t)
        eye = np.eye(m)
        basis = np.vstack([v] + [eye[j] for j in range(r)]
                          + [w] + [eye[j] for j in range(r + 2, m)])
        mu = np.concatenate([a[:r], [a[r] + a[r + 1] - d[0]], a[r + 2:]])
        residual = recurse(mu, d[1:])
        block = np.eye(m)
        block[1:, 1:] = residual
        return block @ basis

    ordered = recurse(lam[p], y[q])
    result = np.empty_like(ordered)
    result[np.ix_(q, p)] = ordered
    return result


def weighted_design(photon_numbers, weights):
    """Numerically solve the exact majorization reduction for positive weights.

    The optimization is convex (equivalently, minimize a convex function).
    All subset inequalities are included; use for small m. The returned numerical
    solution is not an exact-arithmetic optimization certificate.
    """
    n = np.asarray(photon_numbers, dtype=float)
    w = np.asarray(weights, dtype=float)
    if n.shape != w.shape or np.any(n < 0) or np.any(w <= 0):
        raise ValueError("Use nonnegative photon numbers and strictly positive weights")
    m = len(n)
    if n.sum() == 0 or np.ptp(n) < 1e-12:
        return n.copy(), np.eye(m), {"success": True, "message": "constant profile"}
    sorted_n = np.sort(n)[::-1]
    rows, caps = [], []
    for r in range(1, m):
        for subset in itertools.combinations(range(m), r):
            row = np.zeros(m)
            row[list(subset)] = 1
            rows.append(row)
            caps.append(sorted_n[:r].sum())
    constraints = [LinearConstraint(np.asarray(rows), -np.inf, caps),
                   LinearConstraint(np.ones((1, m)), [n.sum()], [n.sum()])]
    answer = minimize(lambda y: -np.dot(w, g(y)), np.full(m, n.mean()),
                      jac=lambda y: -w * np.log1p(1.0 / np.maximum(y, 1e-14)),
                      bounds=[(1e-12, n.max())] * m, constraints=constraints,
                      method="SLSQP", options={"ftol": 1e-12, "maxiter": 1000})
    if not answer.success:
        raise ArithmeticError(answer.message)
    y = answer.x
    o = schur_horn_orthogonal(n, y, tolerance=1e-7)
    info = {"success": bool(answer.success), "message": str(answer.message),
            "utility_per_internal_mode": float(np.dot(w, g(y))),
            "majorization_violation": float(max(0.0, np.max(np.asarray(rows) @ y - caps))),
            "orthogonality_error": float(np.linalg.norm(o @ o.T - np.eye(m))),
            "diagonal_error": float(np.linalg.norm((o ** 2) @ n - y))}
    return y, o, info
