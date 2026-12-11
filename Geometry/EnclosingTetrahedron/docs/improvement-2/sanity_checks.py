#!/usr/bin/env python3
"""Independent floating-point sanity checks (NOT part of the proof).

1. Key inequality of the corner-simplex theorem on random polytopes K containing the tetrahedron P:
       h_K(w_j) + h_K(w_k) + h_K(w_l) + h_K(-w_j-w_k-w_l) <= 3 |K|,   |det(w_j,w_k,w_l)| = (9/2)|P|^2 T.
2. Sharpness for the cube (T = 2 reproduces the exact value 9/2).
3. Random sampling of the finite statement proved by the certificate: for random admissible parameter
   vectors, either a_0+a_1+a_2 >= R-1 or some admissible triple has T >= TAU.

Requires numpy and scipy.
"""
import itertools, sys
import numpy as np
from scipy.spatial import ConvexHull

rng = np.random.default_rng(2026)
V = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], float)
U = -2 * V                     # outward facet area vectors of P
VOLP = 8 / 3


def z(x):
    return (1 + V @ x) / 4


def corner_data(q, m):
    """q: three points; returns (T, w_j, w_k, w_l) for special vertex m after minimum-labelling, or None."""
    tri = [i for i in range(4) if i != m]
    Z = np.array([z(x)[tri] for x in q])
    lab = Z.argmin(0)
    if len(set(lab)) < 3:
        return None
    Z = Z[lab]
    G = Z - np.diag(Z)[None, :]
    T = G[0, 1] * G[1, 2] * G[2, 0] + G[0, 2] * G[2, 1] * G[1, 0]
    j, k, l = tri
    wj = G[1, 2] * U[k] + G[2, 1] * U[l]
    wk = G[0, 2] * U[j] + G[2, 0] * U[l]
    wl = G[0, 1] * U[j] + G[1, 0] * U[k]
    return T, wj, wk, wl


def test_key_inequality(n=20000):
    worst = 0.0; cnt = 0
    for _ in range(n):
        npts = rng.integers(1, 9)
        lam = rng.dirichlet(np.ones(4) * rng.choice([0.3, 1, 3]), size=npts)
        extra = (lam @ (-3 * V)) * rng.uniform(0.3, 1, size=(npts, 1))
        pts = np.vstack([V, extra])
        vol = ConvexHull(pts).volume
        W = rng.dirichlet(np.ones(len(pts)) * 0.3, size=3)
        res = corner_data(W @ pts, rng.integers(0, 4))
        if res is None:
            continue
        T, wj, wk, wl = res
        assert abs(abs(np.linalg.det(np.array([wj, wk, wl]))) - 4.5 * VOLP ** 2 * T) < 1e-8 * (1 + T)
        H = sum((pts @ w).max() for w in (wj, wk, wl, -(wj + wk + wl)))
        worst = max(worst, H / (3 * vol)); cnt += 1
        assert H <= 3 * vol * (1 + 1e-9), "key inequality violated"
    print("1. key inequality: %d random tests, max [sum h_K(w)] / (3|K|) = %.6f  (must be <= 1)" % (cnt, worst))


def test_cube():
    cube = np.array(list(itertools.product([-1, 1], repeat=3)), float)
    T, wj, wk, wl = corner_data(np.array([-V[1], -V[2], -V[3]]), 0)
    H = sum((cube @ w).max() for w in (wj, wk, wl, -(wj + wk + wl)))
    volW = H ** 3 / (6 * abs(np.linalg.det(np.array([wj, wk, wl]))))
    print("2. cube: T = %.6f, competitor tetrahedron volume = %.6f = %.6f |K|, bound |K|^3/(|P|^2 T) = %.6f"
          % (T, volW, volW / 8, 8 ** 3 / (VOLP ** 2 * T)))
    assert abs(volW - 36) < 1e-9 and abs(T - 2) < 1e-12


def othv(x, k):
    return k if k < x else k + 1


def best_T(a, Zc):
    best = 0.0
    pts = []
    for x in range(4):
        row = []
        for o in range(7):
            if o == 0:
                row.append(Zc[x] if x < 3 else None)
            elif o <= 3:
                e = np.zeros(4); e[othv(x, o - 1)] = 1; row.append(e)
            else:
                if x < 3:
                    e = np.zeros(4); e[othv(x, o - 4)] = 1; row.append((e + Zc[x]) / 2)
                else:
                    row.append(None)
        pts.append(row)
    for m in range(4):
        t = [i for i in range(4) if i != m]
        for o in itertools.product(range(7), repeat=3):
            q = [pts[t[k]][o[k]] for k in range(3)]
            if any(p is None for p in q):
                continue
            G = np.array([[q[x][t[y]] - q[y][t[y]] for y in range(3)] for x in range(3)])
            if (G < 0).any():
                continue
            best = max(best, G[0, 1] * G[1, 2] * G[2, 0] + G[0, 2] * G[2, 1] * G[1, 0])
    return best


def test_finite_statement(tau, R, n=3000):
    worst = 1e9; cnt = 0
    while cnt < n:
        a = np.sort(rng.uniform(0, 1.3, 3))[::-1]
        if a.sum() < 1.5:
            continue
        Zc = np.zeros((4, 4)); ok = True
        for l in range(3):
            o = [i for i in range(3) if i != l]
            x0 = rng.uniform(-a[o[0]], 1); x1 = rng.uniform(-a[o[1]], 1); x3 = 1 + a[l] - x0 - x1
            if not (-a[2] <= x3 <= 1):
                ok = False; break
            Zc[l, l] = -a[l]; Zc[l, o[0]] = x0; Zc[l, o[1]] = x1; Zc[l, 3] = x3
        if not ok:
            continue
        cnt += 1
        if a.sum() >= R - 1:
            continue
        T = best_T(a, Zc)
        worst = min(worst, T)
        assert T >= tau, "finite statement violated at a=%s" % a
    print("3. finite statement: %d random admissible configurations, min over samples of max T = %.4f >= TAU = %.4f"
          % (cnt, worst, tau))


if __name__ == "__main__":
    tau = float(sys.argv[1]) if len(sys.argv) > 1 else 1.2
    R = float(sys.argv[2]) if len(sys.argv) > 2 else 3.1875
    test_key_inequality()
    test_cube()
    test_finite_statement(tau, R)
    print("ALL SANITY CHECKS PASSED (floating point; illustrative only)")
