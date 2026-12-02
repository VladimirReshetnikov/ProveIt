#!/usr/bin/env python3
"""Successive source regression for an integer Gaussian causal model.

The observed columns must be in a supplied topological order. The algorithm
regresses each column on previously recovered source columns, rounds the
coefficients to integers, and subtracts their contribution. It maintains the
inverse source Gram matrix by Schur updates. In exact real arithmetic this
uses O(M*n^2+n^3) operations on M samples in n dimensions.

This implementation uses floating-point NumPy arithmetic. Its output is a
numerical demonstration, not an exact certificate for arbitrary real data.
Unbounded coefficient heights can require increasing numerical precision.
The final inverse of the recovered unit triangular integer matrix is exact.
"""

from __future__ import annotations

import numpy as np


def inverse_unit_lower(a):
    """Invert a unit lower triangular integer matrix using Python integers."""
    n = len(a)
    if any(a[i][i] != 1 or any(a[i][j] for j in range(i + 1, n)) for i in range(n)):
        raise ValueError("Expected a unit lower triangular matrix")
    result = [[int(i == j) for j in range(n)] for i in range(n)]
    for j in range(n):
        for i in range(j):
            result[j][i] = -sum(a[j][k] * result[k][i] for k in range(i, j))
    return result


def coefficients_to_mixing(b):
    n = len(b)
    return inverse_unit_lower([[int(i == j) - int(b[i][j]) for j in range(n)] for i in range(n)])


def recover_known_order(samples, center=False):
    """Return integer A, B and numerical diagnostic data.

    center=True subtracts the sample mean first. In the ideal Gaussian model,
    N centered observations supply N-1 Wishart degrees of freedom.
    """
    x = np.asarray(samples, dtype=float)
    if x.ndim != 2 or not np.isfinite(x).all():
        raise ValueError("Expected a finite real M-by-n sample matrix")
    m, n = x.shape
    if m <= n:
        raise ValueError("This numerical implementation requires more samples than variables")
    if center:
        x = x - np.mean(x, axis=0, keepdims=True)
    sources = np.empty_like(x)
    mixing = [[int(i == j) for j in range(n)] for i in range(n)]
    gram_inverse = np.empty((0, 0), dtype=float)
    diagnostics = []
    for j in range(n):
        previous = sources[:, :j]
        if j:
            estimated = gram_inverse @ (previous.T @ x[:, j])
            if not np.isfinite(estimated).all():
                raise ArithmeticError("Nonfinite regression coefficient")
            rounded = [int(round(float(value))) for value in estimated]
            mixing[j][:j] = rounded
            residual = x[:, j] - previous @ np.asarray(rounded, dtype=float)
            cross = previous.T @ residual
            v = gram_inverse @ cross
            schur = float(residual @ residual - cross @ v)
            updated = np.empty((j + 1, j + 1), dtype=float)
            if not schur > 0:
                raise ArithmeticError("Nonpositive numerical Schur complement; use more precision or inspect the data")
            updated[:j, :j] = gram_inverse + np.outer(v, v) / schur
            updated[:j, j] = -v / schur
            updated[j, :j] = -v / schur
            updated[j, j] = 1 / schur
            gram_inverse = updated
            max_round_distance = max(abs(float(z) - k) for z, k in zip(estimated, rounded))
        else:
            residual = x[:, j].copy()
            schur = float(residual @ residual)
            if not schur > 0:
                raise ArithmeticError("First source has zero numerical variance")
            gram_inverse = np.array([[1 / schur]])
            max_round_distance = 0.0
        sources[:, j] = residual
        diagnostics.append({"column": j, "max_distance_to_selected_integer": max_round_distance,
                            "gram_schur_complement": schur})
    inverse = inverse_unit_lower(mixing)
    coefficients = [[int(i == j) - inverse[i][j] for j in range(n)] for i in range(n)]
    return {"mixing_matrix": mixing, "coefficient_matrix": coefficients,
            "recovered_sources": sources, "stage_diagnostics": diagnostics,
            "centered": center, "sample_count": m, "dimension": n,
            "arithmetic_scope": "Floating-point demonstration; final integer triangular inversion is exact"}
