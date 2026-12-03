"""Geometry behind the circumradius law.

All functions are elementary; nothing here depends on the imported theorem.

Conventions (as in the paper).  For a finite point set S in Euclidean space,
W(S) is the mean width of its convex hull, normalised so that a segment has
its own length; for a planar set this is half the perimeter of the hull.
For weights w_i > 0 and points x_i,  FW_w(x) = min_p sum_i w_i |p - x_i|.
"""
from __future__ import annotations

import math
from typing import Sequence, Tuple

import numpy as np
from scipy.optimize import minimize
from scipy.spatial import ConvexHull, QhullError


def heron(a: float, b: float, c: float) -> float:
    s = (a + b + c) / 2
    return math.sqrt(max(0.0, s * (s - a) * (s - b) * (s - c)))


def G(a: float, b: float, c: float) -> float:
    """The function of Theorem 1.1, for arbitrary positive a, b, c.

    largest >= sum of the others      -> sum of the two smaller
    right or obtuse triangle          -> largest side
    acute triangle                    -> diameter of the circumscribed circle
    """
    x, y, z = sorted((a, b, c))
    if z >= x + y:
        return x + y
    if z * z >= x * x + y * y:
        return z
    return x * y * z / (2 * heron(x, y, z))


def fermat_weber(X: np.ndarray, w: Sequence[float]) -> Tuple[float, np.ndarray]:
    """Value and a minimiser of p -> sum_i w_i |p - x_i| (convex).

    A site x_j is optimal exactly when the pull of the other sites on it has
    magnitude at most the total weight sitting at x_j; otherwise the minimiser
    is not a site and Weiszfeld's iteration converges to it.
    """
    X = np.asarray(X, float)
    w = np.asarray(w, float)
    f = lambda p: float(np.sum(w * np.sqrt(((X - p) ** 2).sum(1))))
    scale = max(1e-300, float(np.abs(X - X.mean(0)).max()))
    for j in range(len(X)):
        diff = X - X[j]
        d = np.sqrt((diff ** 2).sum(1))
        here = d <= 1e-12 * scale
        pull = (w[~here, None] * diff[~here] / d[~here, None]).sum(0)
        if math.hypot(*pull) <= w[here].sum() * (1 + 1e-12) if len(pull) == 2 \
                else np.linalg.norm(pull) <= w[here].sum() * (1 + 1e-12):
            return f(X[j]), X[j].copy()
    p = (w[:, None] * X).sum(0) / w.sum()
    for _ in range(100000):
        d = np.sqrt(((X - p) ** 2).sum(1))
        if d.min() < 1e-14 * scale:
            break
        q = (w[:, None] * X / d[:, None]).sum(0) / (w / d).sum()
        if np.abs(q - p).max() < 1e-15 * scale:
            p = q
            break
        p = q
    return f(p), p


def mean_width_planar(X: np.ndarray) -> float:
    """Half the perimeter of the convex hull (a segment counts twice)."""
    X = np.asarray(X, float)
    try:
        hull = ConvexHull(X)
        P = X[hull.vertices]
        return 0.5 * float(np.sum(np.sqrt(((P - np.roll(P, 1, 0)) ** 2).sum(1))))
    except QhullError:                       # collinear or coincident points
        c = X.mean(0)
        _u, _s, vt = np.linalg.svd(X - c)
        t = (X - c) @ vt[0]
        return float(t.max() - t.min())


def mean_width_mc(X: np.ndarray, Gs: np.ndarray) -> float:
    """sqrt(2 pi) E max_i <g, x_i> with a fixed Gaussian sample Gs."""
    return math.sqrt(2 * math.pi) * float(np.mean(np.max(Gs @ np.asarray(X).T, axis=1)))


def extremal_triangle(a: float, b: float, c: float) -> np.ndarray:
    """For an ACUTE weight triangle (sides a, b, c), the triangle x with
    interior angles A_i = pi - 2 beta_i, where beta_i is the angle of the
    weight triangle opposite the i-th weight.  Returns the three vertices,
    scaled to inradius 1 with incentre at the origin."""
    w = (a, b, c)
    beta = [math.acos((w[(i + 1) % 3] ** 2 + w[(i + 2) % 3] ** 2 - w[i] ** 2)
                      / (2 * w[(i + 1) % 3] * w[(i + 2) % 3])) for i in range(3)]
    half = [math.pi / 2 - bt for bt in beta]          # half angles alpha_i = A_i / 2
    # directions from the incentre to the vertices: consecutive vertices are
    # separated by the angle pi - (alpha_i + alpha_j) = pi/2 + alpha_k
    ang = [0.0]
    ang.append(ang[0] + math.pi / 2 + half[2])
    ang.append(ang[1] + math.pi / 2 + half[0])
    return np.array([[math.cos(t) / math.sin(h), math.sin(t) / math.sin(h)]
                     for t, h in zip(ang, half)])


def sup_ratio_numeric(w: Sequence[float], restarts: int = 8, seed: int = 0) -> float:
    """Numerical supremum of FW_w / W over planar triangles (three sites)."""
    rng = np.random.default_rng(seed)
    w = np.asarray(w, float)

    def neg(v):
        X = np.array([[0.0, 0.0], [1.0, 0.0], [v[0], v[1]]])
        Wd = mean_width_planar(X)
        return -fermat_weber(X, w)[0] / Wd

    best = 0.0
    for perm in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        wp = w[list(perm)]

        def negp(v, wp=wp):
            X = np.array([[0.0, 0.0], [1.0, 0.0], [v[0], v[1]]])
            return -fermat_weber(X, wp)[0] / mean_width_planar(X)

        for _ in range(restarts):
            v0 = rng.normal(size=2) * rng.choice([0.05, 0.5, 2.0]) + np.array([0.5, 0.0])
            r = minimize(negp, v0, method="Nelder-Mead",
                         options={"xatol": 1e-10, "fatol": 1e-13, "maxiter": 4000})
            best = max(best, -r.fun)
    return best
