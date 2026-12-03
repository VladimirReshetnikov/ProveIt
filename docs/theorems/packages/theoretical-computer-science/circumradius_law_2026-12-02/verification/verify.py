"""Numerical checks for the circumradius law.

Run:  python3 verify.py            (a few minutes)
      python3 verify.py --quick    (under a minute)

The checks concern the convex-geometric part of the paper (Section 4), which
is elementary and proved in full there, and the arithmetic of the corollaries.
They do not and cannot test the imported theorem on Euclidean prices.
"""
from __future__ import annotations

import math
import sys
import time

import numpy as np
from scipy.optimize import minimize

from geometry import (G, heron, fermat_weber, mean_width_planar, mean_width_mc,
                      extremal_triangle, sup_ratio_numeric)

QUICK = "--quick" in sys.argv
rng = np.random.default_rng(20261202)
t0 = time.time()
failures = 0


def check(cond, msg):
    global failures
    if not cond:
        failures += 1
        print("   FAILED:", msg)


def random_weights():
    kind = rng.integers(4)
    if kind == 0:                                   # generic
        return tuple(rng.uniform(0.2, 3.0, 3))
    if kind == 1:                                   # nearly balanced (acute)
        return tuple(1 + rng.uniform(-0.2, 0.2, 3))
    if kind == 2:                                   # one dominant weight
        a, b = rng.uniform(0.2, 1.0, 2)
        return (a, b, a + b + rng.uniform(-0.3, 1.0))
    a, b = rng.uniform(0.5, 2.0, 2)                 # near the right-angle threshold
    return (a, b, math.sqrt(a * a + b * b) * (1 + rng.uniform(-0.05, 0.05)))


# ---------------------------------------------------------------------------
print("== Check 1: sup over triangles of FW_w / W equals G(w)  (Theorem 4.1)")
worst = 0.0
n1 = 8 if QUICK else 40
kinds = {"acute": 0, "right/obtuse": 0, "not a triangle": 0}
for i in range(n1):
    w = random_weights()
    x, y, z = sorted(w)
    kinds["not a triangle" if z >= x + y else "right/obtuse" if z * z >= x * x + y * y else "acute"] += 1
    num = sup_ratio_numeric(w, restarts=2 if QUICK else 4, seed=i)
    err = abs(num - G(*w)) / G(*w)
    worst = max(worst, err)
    check(num <= G(*w) * (1 + 1e-9), f"numerical supremum exceeds G at w={w}")
    check(err < 2e-5, f"closed form mismatch at w={w}: {num} vs {G(*w)}")
print(f"   {n1} weight triples ({kinds}); largest relative gap {worst:.1e}")

# ---------------------------------------------------------------------------
print("== Check 2: the inequality FW_w(x) <= G(w) W(x) on random triangles")
n2 = 20000 if QUICK else 200000
viol = 0
tight = 0.0
for _ in range(n2):
    w = random_weights()
    X = rng.normal(size=(3, 2)) * rng.choice([0.1, 1.0, 10.0])
    if rng.random() < 0.2:                           # nearly degenerate triangles
        X[2] = X[0] + (X[1] - X[0]) * rng.uniform(-0.5, 1.5) + rng.normal(size=2) * 1e-3
    val = fermat_weber(X, w)[0]
    Wd = mean_width_planar(X)
    r = val / (G(*w) * Wd)
    tight = max(tight, r)
    viol += r > 1 + 1e-9
check(viol == 0, f"{viol} violations")
print(f"   {n2} random (weights, triangle) pairs: no violation; largest ratio {tight:.6f}")

# ---------------------------------------------------------------------------
print("== Check 3: equality at the extremal triangle (acute weights)")
worst = 0.0
cnt = 0
while cnt < (200 if QUICK else 2000):
    w = tuple(1 + rng.uniform(-0.6, 0.6, 3))
    x, y, z = sorted(w)
    if z * z >= 0.98 * (x * x + y * y):
        continue
    cnt += 1
    X = extremal_triangle(*w)
    val, p = fermat_weber(X, w)
    worst = max(worst, abs(val / mean_width_planar(X) - G(*w)) / G(*w))
    check(np.hypot(*p) < 1e-6, "Fermat point is not the incentre")
check(worst < 1e-9, f"equality fails: {worst}")
print(f"   {cnt} acute weight triangles: FW/W = circumdiameter to relative error {worst:.1e};")
print("   the weighted Fermat point is the incentre in every case")

# ---------------------------------------------------------------------------
print("== Check 4: moments of arcs (Lemma 4.3) and of the half circle (Lemma 4.4)")
phi = (np.arange(400000) + 0.5) * 2 * math.pi / 400000
U = np.stack([np.cos(phi), np.sin(phi)], 1)
dsig = (2 * math.pi / 400000) / 2                    # d sigma = d phi / 2
worst = 0.0
for _ in range(50):
    w = tuple(1 + rng.uniform(-0.5, 0.5, 3))
    x, y, z = sorted(w)
    if z >= x + y:
        continue
    beta = [math.acos((w[(i + 1) % 3] ** 2 + w[(i + 2) % 3] ** 2 - w[i] ** 2)
                      / (2 * w[(i + 1) % 3] * w[(i + 2) % 3])) for i in range(3)]
    centre = [0.0, beta[0] + beta[1], beta[0] + 2 * beta[1] + beta[2]]
    twoR = w[0] / math.sin(beta[0])
    ms = []
    for i in range(3):
        d = (phi - centre[i] + math.pi) % (2 * math.pi) - math.pi
        m = U[np.abs(d) < beta[i]].sum(0) * dsig
        ms.append(m)
        target = math.sin(beta[i]) * np.array([math.cos(centre[i]), math.sin(centre[i])])
        worst = max(worst, float(np.abs(m - target).max()))
    worst = max(worst, float(np.abs(sum(ms)).max()))
    # the vectors 2R m_i have lengths w_i and sum to zero
    worst = max(worst, max(abs(twoR * np.hypot(*ms[i]) - w[i]) for i in range(3)))
check(worst < 1e-4, f"arc moments off by {worst}")
half = (phi > 0) & (phi < math.pi)
w2 = 0.0
for psi in np.linspace(-math.pi, math.pi, 73):
    yv = np.array([math.cos(psi), math.sin(psi)])
    s = np.maximum(U[half] @ yv, 0).sum() * dsig
    w2 = max(w2, abs(s - (1 + math.sin(psi)) / 2))
check(w2 < 1e-4, f"half-circle support function off by {w2}")
print(f"   arc moments sin(beta_i) f_i and closure: error {worst:.1e};"
      f" half-circle support function (1+sin psi)/2: error {w2:.1e}")

# ---------------------------------------------------------------------------
print("== Check 5: G is continuous and nondecreasing in each argument")
bad = 0
for _ in range(20000 if QUICK else 200000):
    t = rng.uniform(0.01, 3, 3)
    w = t + rng.uniform(0, 1, 3) * rng.integers(0, 2, 3)
    bad += G(*t) > G(*w) + 1e-12
    e = rng.normal(size=3) * 1e-7
    bad += abs(G(*(t + e)) - G(*t)) > 1e-4
check(bad == 0, f"{bad} monotonicity or continuity failures")
print("   no failure on random pairs t <= w and on small perturbations")

# ---------------------------------------------------------------------------
print("== Check 6: odd orders.  k = 2m+1 parties with equal weights")
print("   (the paper claims only the lower bound G(m,m,1) and the upper bound 2m(m+1)/(2m+1))")
for m in ((2, 3) if QUICK else (2, 3, 4)):
    k = 2 * m + 1
    w = np.ones(k)
    # exact three-cluster placement: m sites at two vertices, one site at the third
    T3 = extremal_triangle(m, m, 1)
    Xc = np.array([T3[0]] * m + [T3[1]] * m + [T3[2]])
    exact = fermat_weber(Xc, w)[0] / mean_width_planar(Xc)
    lower = G(m, m, 1)
    upper = 2 * m * (m + 1) / (2 * m + 1)
    check(abs(exact - lower) < 1e-9, "three-cluster placement does not give G(m,m,1)")
    best = 0.0
    for r in range(4 if QUICK else 12):
        def neg(v):
            X = v.reshape(k, 2)
            Wd = mean_width_planar(X)
            return 0.0 if Wd < 1e-9 else -fermat_weber(X, w)[0] / Wd
        v0 = rng.normal(size=2 * k) if r % 2 else (Xc + rng.normal(size=(k, 2)) * 0.2).ravel()
        res = minimize(neg, v0, method="Nelder-Mead",
                       options={"xatol": 1e-9, "fatol": 1e-12, "maxiter": 12000, "maxfev": 12000})
        best = max(best, -res.fun)
    check(best <= upper + 1e-9, "general upper bound violated")
    note = "none better found" if best <= lower + 1e-7 else "A BETTER PLACEMENT WAS FOUND"
    print(f"   k={k}: flattening {m};  three clusters {exact:.6f} = G(m,m,1);  random search over "
          f"planar placements {best:.6f} ({note});  upper bound {upper:.6f}")

# ---------------------------------------------------------------------------
print("== Check 7: the general bound FW_w <= (2 mu / Omega) W in dimensions 2 and 5")
Gs = rng.standard_normal((20000 if QUICK else 60000, 5))
viol = 0
for _ in range(300 if QUICK else 2000):
    k = int(rng.integers(3, 8))
    w = rng.uniform(0.2, 2.0, k)
    Om = w.sum()
    mu = max(sum(w[i] for i in range(k) if (mask >> i) & 1) *
             (Om - sum(w[i] for i in range(k) if (mask >> i) & 1))
             for mask in range(1, 2 ** k - 1))
    X2 = rng.normal(size=(k, 2))
    viol += fermat_weber(X2, w)[0] > (2 * mu / Om) * mean_width_planar(X2) * (1 + 1e-9)
    X5 = rng.normal(size=(k, 5))
    viol += fermat_weber(X5, w)[0] > (2 * mu / Om) * mean_width_mc(X5, Gs) * 1.03
check(viol == 0, f"{viol} violations of the general upper bound")
print("   no violation (mean width in dimension 5 by Monte Carlo, 3% tolerance)")

# ---------------------------------------------------------------------------
print("== Check 8: values quoted in the paper")
check(abs(G(1, 1, 1) - 2 / math.sqrt(3)) < 1e-12, "balanced value")
for c in (0.25, 0.5, 1.0, 1.2, 1.4):
    check(abs(G(1, 1, c) - 2 / math.sqrt(4 - c * c)) < 1e-12, "isosceles formula")
check(abs(G(1, 1, math.sqrt(2)) - math.sqrt(2)) < 1e-9 and G(1, 1, 1.45) == 1.45, "threshold sqrt 2")
for m in range(1, 60):
    check(abs(G(m, m, 1) - 2 * m * m / math.sqrt(4 * m * m - 1)) < 1e-9, "odd-order formula")
    check(m + 1 / (8 * m) < G(m, m, 1) < m + 1 / (8 * m) + 1 / (30 * m ** 3), "odd-order expansion")
print("   G(1,1,1) = 2/sqrt 3;  G(1,1,c) = 2/sqrt(4-c^2) for c < sqrt 2 and c beyond;")
print("   G(m,m,1) = 2m^2/sqrt(4m^2-1), with m + 1/(8m) < G(m,m,1) < m + 1/(8m) + 1/(30m^3)")
print("   format (a,b,c)            largest flattening   G(a,b,c)   smallest pair sum")
for w in [(1, 1, 1), (1, 1, 0.5), (1, 1, 1.2), (1, 1, 1.5), (2, 2, 1), (3, 3, 1), (3, 4, 5), (4, 5, 6)]:
    print(f"   {str(w):24s}  {max(w):8.4f}            {G(*w):8.4f}   {sum(w) - max(w):8.4f}")


def omega(a, b, c):
    """The rectangular exponent as catalogued (OpenAI 379.6, formalization note)."""
    x, y, z = sorted((a, b, c), reverse=True)
    return x + y + max(0.0, (x + y) * z - x * y) ** 2 / (4 * x * y * z)


gap, n_eq, n_eq_bad = -1.0, 0, 0
for v in rng.uniform(0.01, 1, (50000 if QUICK else 400000, 3)):
    fmt = (v[0] + v[1], v[1] + v[2], v[2] + v[0])
    om, g = omega(*v), G(*fmt)
    gap = max(gap, om - g)
    if abs(om - g) < 1e-10:
        n_eq += 1
        if abs(g - max(fmt)) > 1e-10:           # equality away from the flattening value
            n_eq_bad += 1
check(gap <= 1e-12, "catalogued rectangular exponent exceeds G of its format")
check(n_eq_bad == 0, "omega = G at a point where G exceeds the largest flattening")
print(f"   catalogued omega(x,y,z) <= G(x+y, y+z, z+x) on a random grid (largest excess {gap:.1e});")
print(f"   equality at {n_eq} grid points, all with omega = G = largest format exponent")
print(f"   square case: omega = {omega(1, 1, 1)} < G(2,2,2) = {G(2, 2, 2):.6f}")

print()
print(f"elapsed {time.time() - t0:.1f}s;  failures: {failures}")
sys.exit(1 if failures else 0)
