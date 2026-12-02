"""
mmsum.py -- reference implementation of the objects in the paper
"The exact asymptotic sum formula for matrix multiplication".

Conventions (identical to the paper)
------------------------------------
<A,B,C> is the tensor of (A x B) times (B x C) matrix multiplication.
Its three legs have dimensions (AB, BC, CA).  A point a = (a1,a2,a3) >= 0
assigns the value  (AB)^a1 (BC)^a2 (CA)^a3  to <A,B,C>.

D(a)   = a1 + a2 + a3 - eta(a),   eta(a) = 1 / (1/a1 + 1/a2 + 1/a3)   (0 on the boundary)
cA     = { a >= 0 : D(a) <= 1 }                      ("curved simplex")
Omega  = rectangular exponent function (imported input, sorted closed form)
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction

import numpy as np
from scipy.optimize import minimize


# ----------------------------------------------------------------------------
# The imported formula, exactly as in the Lean comparator statement
# ----------------------------------------------------------------------------
def omega_sorted(a: float, b: float, c: float) -> float:
    """formalOmega F a b c of OpenAI's MatrixExponent.lean (rectangular_exponent)."""
    A, B, C = max(a, 0.0), max(b, 0.0), max(c, 0.0)
    x = max(A, B, C)
    z = min(A, B, C)
    y = A + B + C - x - z
    if x * y * z == 0:
        return x + y
    return x + y + max((x + y) * z - x * y, 0.0) ** 2 / (4 * x * y * z)


def omega_exact(a: Fraction, b: Fraction, c: Fraction) -> Fraction:
    """Same formula in exact rational arithmetic."""
    A, B, C = max(a, Fraction(0)), max(b, Fraction(0)), max(c, Fraction(0))
    x = max(A, B, C)
    z = min(A, B, C)
    y = A + B + C - x - z
    if x * y * z == 0:
        return x + y
    return x + y + max((x + y) * z - x * y, Fraction(0)) ** 2 / (4 * x * y * z)


# ----------------------------------------------------------------------------
# The symmetric form of Proposition 2.1
# ----------------------------------------------------------------------------
def is_triangle(x: float, y: float, z: float) -> bool:
    """True iff x,y,z > 0 and 1/x, 1/y, 1/z satisfy the (weak) triangle inequalities."""
    if min(x, y, z) <= 0:
        return False
    p, q, r = 1 / x, 1 / y, 1 / z
    return p <= q + r and q <= p + r and r <= p + q


def omega_symmetric(x: float, y: float, z: float) -> float:
    if is_triangle(x, y, z):
        s = x * y + y * z + z * x
        return s * s / (4 * x * y * z)
    return max(x + y, y + z, z + x)


# ----------------------------------------------------------------------------
# The curved simplex
# ----------------------------------------------------------------------------
def eta(a) -> float:
    a1, a2, a3 = a
    if min(a1, a2, a3) <= 0:
        return 0.0
    return 1.0 / (1 / a1 + 1 / a2 + 1 / a3)


def D(a) -> float:
    return a[0] + a[1] + a[2] - eta(a)


def legs_log(x: float, y: float, z: float):
    """log leg dimensions (AB, BC, CA) of <A,B,C> with (x,y,z) = (log A, log B, log C)."""
    return (x + y, y + z, z + x)


def maximiser(x: float, y: float, z: float):
    """The maximiser a(u) of <c,a> over cA given by Proposition 2.1 (one maximiser
    in the non-strict cases)."""
    c = legs_log(x, y, z)
    if min(x, y, z) > 0:
        s = x * y + y * z + z * x
        w = ((s - 2 * x * y) / s, (s - 2 * y * z) / s, (s - 2 * z * x) / s)
        if min(w) > 0:
            kappa = 1.0 / (sum(1 / wi for wi in w) - 1.0)
            return tuple(kappa / wi for wi in w)
    i = max(range(3), key=lambda j: c[j])
    e = [0.0, 0.0, 0.0]
    e[i] = 1.0
    return tuple(e)


def surface_point(s1: float, s2: float):
    """Parametrisation of the positive part of {D = 1}: w in the open simplex,
    a_i = kappa / w_i with kappa = 1/(sum 1/w_i - 1)."""
    w = (s1, s2, 1.0 - s1 - s2)
    kappa = 1.0 / (sum(1 / wi for wi in w) - 1.0)
    return tuple(kappa / wi for wi in w)


# ----------------------------------------------------------------------------
# Brute-force maximisation over cA (independent of the closed form)
# ----------------------------------------------------------------------------
def max_linear_bruteforce(c, grid: int = 400) -> float:
    """max of <c,a> over cA by a grid over the surface {D=1} plus the three vertices."""
    best = max(c)
    for i in range(1, grid):
        for j in range(1, grid - i):
            a = surface_point(i / grid, j / grid)
            v = c[0] * a[0] + c[1] * a[1] + c[2] * a[2]
            if v > best:
                best = v
    return best


def max_linear_slsqp(c, restarts: int = 12, seed: int = 0) -> float:
    rng = np.random.default_rng(seed)
    best = max(c)
    cons = [{"type": "ineq", "fun": lambda a: 1.0 - D(a)}]
    for _ in range(restarts):
        a0 = rng.uniform(0.05, 0.5, size=3)
        res = minimize(lambda a: -float(np.dot(c, a)), a0, method="SLSQP",
                       bounds=[(1e-9, 2.0)] * 3, constraints=cons,
                       options={"ftol": 1e-13, "maxiter": 500})
        if res.success and D(res.x) <= 1 + 1e-9:
            best = max(best, -res.fun)
    return best


# ----------------------------------------------------------------------------
# Direct sums
# ----------------------------------------------------------------------------
def value(a, summands) -> float:
    """sum_i mult_i * (A_i B_i)^a1 (B_i C_i)^a2 (C_i A_i)^a3 for summands
    given as tuples (A,B,C) or (A,B,C,mult)."""
    tot = 0.0
    for s in summands:
        A, B, C = s[0], s[1], s[2]
        m = s[3] if len(s) > 3 else 1
        tot += m * (A * B) ** a[0] * (B * C) ** a[1] * (C * A) ** a[2]
    return tot


def asymptotic_rank_sum(summands, grid: int = 240, polish: bool = True):
    """max over cA of value(a, summands).  Returns (value, argmax)."""
    best, arg = -1.0, None
    for i in range(3):
        e = [0.0, 0.0, 0.0]
        e[i] = 1.0
        v = value(e, summands)
        if v > best:
            best, arg = v, tuple(e)
    cand = []
    for i in range(1, grid):
        for j in range(1, grid - i):
            w = (i / grid, j / grid)
            a = surface_point(*w)
            v = value(a, summands)
            cand.append((v, w))
            if v > best:
                best, arg = v, a
    if polish:
        cand.sort(reverse=True)
        for v0, w0 in cand[:5]:
            def f(w):
                if w[0] <= 1e-12 or w[1] <= 1e-12 or w[0] + w[1] >= 1 - 1e-12:
                    return 1e300
                return -value(surface_point(w[0], w[1]), summands)
            res = minimize(f, np.array(w0), method="Nelder-Mead",
                           options={"xatol": 1e-13, "fatol": 1e-13, "maxiter": 4000})
            if -res.fun > best:
                best, arg = -res.fun, surface_point(res.x[0], res.x[1])
    return best, arg


def asymptotic_rank(A: int, B: int, C: int) -> float:
    return math.exp(omega_sorted(math.log(A), math.log(B), math.log(C)))


def asymptotic_subrank_sum(summands, grid: int = 400) -> float:
    """Strassen's formula for tight tensors: min over the flat simplex."""
    best = float("inf")
    for i in range(grid + 1):
        for j in range(grid + 1 - i):
            th = (i / grid, j / grid, 1 - (i + j) / grid)
            best = min(best, value(th, summands))
    return best
