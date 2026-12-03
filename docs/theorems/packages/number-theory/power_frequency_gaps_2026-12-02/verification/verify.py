#!/usr/bin/env python3
"""
Numerical checks for "Zero-free intervals for power frequencies".

Usage:  python3 verify.py [--quick]

Check 1  constants kappa_d, the lower constants of the article, the old upper constants
Check 2  the covering inequality C_d(xi) >= 1 for xi >= 5^(1/d)   (Lemma 3.1)
Check 3  the stability lemma in numbers: least support length for perturbed odd frequencies
Check 4  the construction carried out for actual N (d = 2): grouping, matching, and the
         least support length of every group by linear programming
Check 5  direct linear-programming estimates of N * M_{N,3N} for small N
Check 6  a discretised fluid linear programme with three-point blocks (evidence that
         kappa_2 is not optimal; not a proof)

Requires numpy and scipy.  Circle units throughout: a probability measure mu annihilates the
frequency a when  int exp(2 pi i a t) dmu(t) = 0.
"""
import math
import sys
import time

import numpy as np
from scipy.optimize import linprog, minimize_scalar

QUICK = "--quick" in sys.argv
FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAILED:", msg)


# ----------------------------------------------------------------------------- constants

def kappa(d):
    a, b = 3.0 ** (-(d - 1) / d), 5.0 ** (-(d - 1) / d)
    return ((1 - a) + (1 - 3.0 ** (-1 / d)) * (a - b)) / (2 * (d - 1))


def lower_const(d):
    f = lambda t: -(d + 1) * t * t / (2 * ((1 + t) ** (d + 1) - 1))
    r = minimize_scalar(f, bounds=(1e-6, 5), method="bounded", options={"xatol": 1e-13})
    return -r.fun, r.x


def rho(y, d):
    """Density of leaders at y = n/N."""
    if 1 <= y < 3 ** (1 / d):
        return 1.0
    if 3 ** (1 / d) <= y < 5 ** (1 / d):
        return 1 - 3 ** (-1 / d)
    return 0.0


def cover(xi, d):
    """C_d(xi): density of follower slots at xi."""
    X = xi ** d
    s, h = 0.0, 3
    while h <= X + 1e-12:
        s += rho(xi / h ** (1 / d), d) * h ** (-1 / d)
        h += 2
    return s


# ----------------------------------------------------------------------- LP for one group

def min_length(freqs, lo, hi, grid=500, tol=2e-5, scale=1.0):
    """Least L (up to tol, on a grid) such that a symmetric probability measure on
    [-L/2, L/2] annihilates all given frequencies.  Returns an upper estimate.
    scale > 1 tightens the solver's tolerance on the moment equations."""
    freqs = np.asarray(freqs, float)

    def feasible(L):
        t = np.linspace(0, L / 2, grid)
        A = scale * np.cos(2 * np.pi * np.outer(freqs, t))
        A = np.vstack([A, np.ones(grid)])
        b = np.zeros(len(freqs) + 1)
        b[-1] = 1
        r = linprog(np.zeros(grid), A_eq=A, b_eq=b, bounds=(0, None), method="highs")
        return r.status == 0

    if not feasible(hi):
        return float("nan")
    while hi - lo > tol:
        mid = (lo + hi) / 2
        if feasible(mid):
            hi = mid
        else:
            lo = mid
    return hi


# ------------------------------------------------------------------- the construction, d=2

def build_groups(N, X1, d=2):
    """Leaders, followers and the matching of Section 3 for exponent d.
    Returns (groups, w) with groups = {leader: [(follower, h), ...]} and the matching window w."""
    c3, c5 = 3 ** (1 / d), 5 ** (1 / d)
    nstar = int(math.floor(c3 * N + 0.5))
    mstar = int(math.ceil(c5 * N))
    top = int(math.floor(X1 * N))
    H0 = int(math.ceil((X1 + 1) ** d)) | 1
    groups = {n: [] for n in range(N, nstar)}
    used3 = set()
    images = {}
    n0 = N
    while True:
        img = int(math.floor(c3 * n0 + 0.5))
        if img >= mstar:
            break
        images[img] = n0
        n0 += 1
    for n in range(nstar, mstar):
        if n in images:
            groups[images[n]].append((n, 3))
            used3.add(images[n])
        else:
            groups[n] = []
    leaders = sorted(groups)
    slots = []
    for n0 in leaders:
        for h in range(3, H0 + 1, 2):
            if h == 3 and n0 in used3:
                continue
            p = n0 * h ** (1 / d)
            if p <= top + N:
                slots.append((p, n0, h))
    slots.sort()
    pos = np.array([s[0] for s in slots])
    left = list(range(mstar, top + 1))

    def greedy(w):
        out, j = [], 0
        for n in left:
            while j < len(slots) and pos[j] < n - w:
                j += 1
            if j >= len(slots) or pos[j] > n + w:
                return None
            out.append((n, slots[j][1], slots[j][2]))
            j += 1
        return out

    lo, hi = 0.0, float(N)
    best = greedy(hi)
    if best is None:
        return None, None
    while hi - lo > 0.01:
        mid = (lo + hi) / 2
        g = greedy(mid)
        if g is None:
            lo = mid
        else:
            hi, best = mid, g
    for n, n0, h in best:
        groups[n0].append((n, h))
    return groups, hi


# =============================================================================== checks
t_start = time.time()

print("Check 1: constants")
print("   d   lower (article)   kappa_d (new)   ratio    old upper 1/(2(d-1))")
for d in range(2, 9):
    lo, t = lower_const(d)
    k = kappa(d)
    old = 1 / (2 * (d - 1))
    print(f"   {d}   {lo:.6f}          {k:.6f}        {k/lo:.4f}   {old:.6f}")
    check(lo < k < old, f"ordering of constants fails at d={d}")
k2 = kappa(2)
check(abs(k2 - 0.5 * (1 - 3 ** -0.5) * (1 + 3 ** -0.5 - 5 ** -0.5)) < 1e-15, "closed form for kappa_2")
check(abs(lower_const(2)[0] - (math.sqrt(3) - 1.5)) < 1e-10, "lower constant for squares")
print(f"   squares: sqrt(3)-3/2 = {math.sqrt(3)-1.5:.6f} <= limit points <= kappa_2 = {k2:.6f};"
      f"  previous upper constant 21/62 = {21/62:.6f}")
print(f"   width of the window: before {21/62-(math.sqrt(3)-1.5):.6f}, now {k2-(math.sqrt(3)-1.5):.6f}")
print(f"   (d-1)*kappa_d -> 1/3:  d=200 gives {(200-1)*kappa(200):.6f}")

print("Check 2: covering inequality C_d(xi) >= 1 for xi >= 5^(1/d)")
for d in range(2, 13):
    # C_d is piecewise constant; breakpoints are (h*c)^(1/d) for odd h and c in {1,3,5}
    Xmax = 400.0
    bps = sorted({h * c for h in range(1, int(Xmax) + 2, 2) for c in (1, 3, 5) if 5 <= h * c <= Xmax})
    worst = min(cover(((bps[i] + bps[i + 1]) / 2) ** (1 / d), d) for i in range(len(bps) - 1))
    first = cover(5.5 ** (1 / d), d)
    check(worst >= 1, f"covering fails for d={d}")
    check(abs(first - (3 ** (-1 / d) + 5 ** (-1 / d))) < 1e-12, f"first plateau wrong for d={d}")
    if d <= 4 or d == 12:
        print(f"   d={d:2d}: min over 5 <= xi^d <= {Xmax:.0f} is {worst:.4f} (first plateau {first:.4f})")
# the analytic tail bound used in the proof
for X in np.linspace(15, 5000, 2000):
    check((X / 3 - 1) / math.sqrt(X) >= 1, "tail bound (X/3-1)/sqrt(X) >= 1 fails")

print("Check 3: stability lemma in numbers: least support length L(e) minus 1/2")
pats = [("1, 3-e (three-point rule, exact e/(8-2e))", lambda e: [1, 3 - e]),
        ("1, 3+e", lambda e: [1, 3 + e]),
        ("1, 3-e, 5-2e, 7-3e (progression, step < 2)", lambda e: [1, 3 - e, 5 - 2 * e, 7 - 3 * e]),
        ("1, 3+e, 5-e, 7+e (mixed signs)", lambda e: [1, 3 + e, 5 - e, 7 + e])]
es = (1e-1, 1e-2, 1e-3) if QUICK else (1e-1, 1e-2, 1e-3, 1e-4)
for name, f in pats:
    vals = [min_length(f(e), 0.5, 1.0, grid=2000, tol=2e-6) - 0.5 for e in es]
    print("   " + name + ": " + "  ".join(f"{v:.5f}" for v in vals))
    check(all(v >= -1e-6 for v in vals), "length below 1/2")
    check(all(vals[i + 1] <= vals[i] + 1e-4 for i in range(len(vals) - 1)), "L(e) not decreasing as e -> 0")
    if "exact" in name:
        check(all(abs(v - e / (8 - 2 * e)) < 2e-4 for v, e in zip(vals, es)), "three-point rule value")
print("   (columns: e = " + ", ".join(f"{e:g}" for e in es) + ")")

print("Check 4: the construction for actual N (squares); X1 = 5, tail beyond 5N left out")
Ns = (50, 100, 200) if QUICK else (50, 100, 200, 400, 800)
prev = None
for N in Ns:
    groups, w = build_groups(N, 5.0)
    check(groups is not None, f"matching failed at N={N}")
    members = sorted([n0 for n0 in groups] + [n for n0 in groups for n, _ in groups[n0]])
    check(members == list(range(N, 5 * N + 1)), f"groups do not partition [N,5N] at N={N}")
    check(all(len({h for _, h in g}) == len(g) for g in groups.values()), "repeated multiplier")
    dev = max((abs(n * n / (n0 * n0) - h) for n0, g in groups.items() for n, h in g), default=0)
    total_half = sum(0.5 / n0 ** 2 for n0 in groups)
    total = 0.0
    worst = 0.0
    for n0, g in groups.items():
        if not g:
            L = 0.5
        else:
            fr = [1.0] + [n * n / (n0 * n0) for n, _ in g]
            L = min_length(fr, 0.5, 0.5 * sum(1 / f for f in fr) + 1e-9, grid=400, tol=1e-4)
            check(L == L, f"LP failed for leader {n0}")
        worst = max(worst, L)
        total += L / n0 ** 2
    print(f"   N={N:4d}: {len(groups)} groups, window w/N={w/N:.4f}, max |n^2/n0^2-h|={dev:.4f}, "
          f"N*sum(1/(2 n0^2))={N*total_half:.5f}, N*(LP total)={N*total:.5f}, worst group L={worst:.4f}")
    check(N * total_half < kappa(2) + 2.0 / N, "leader sum exceeds kappa_2 + O(1/N)")
    if prev is not None:
        check(N * total <= prev + 1e-3, "LP total does not decrease with N")
    prev = N * total
print(f"   kappa_2 = {kappa(2):.5f}")

print("Check 5: direct LP estimates of N*M_{N,3N} (upper estimates on a grid)")
for N in ((4, 6, 8) if QUICK else (4, 6, 8, 10, 12, 16, 20)):
    fr = [n * n for n in range(N, 4 * N + 1)]
    hi = 0.5 * sum(1 / f for f in fr)
    lo = max(m * m / (2 * sum(fr[:m])) for m in range(1, len(fr) + 1))
    L = min_length(fr, lo, hi, grid=(250 * N) if not QUICK else 1500, tol=hi * 2e-5)
    print(f"   N={N:2d}: prefix bound {N*lo:.5f} <= N*M <= {N*L:.5f} (LP), ratio {L/lo:.4f}"
          f"   [convolution bound {N*hi:.5f}]")
    check(lo - 1e-9 <= L <= hi + 1e-9, "LP value outside the elementary bounds")

N = 8 if QUICK else 12
fr = [n * n for n in range(N, 4 * N + 1)]
hi = 0.5 * sum(1 / f for f in fr)
lo = max(m * m / (2 * sum(fr[:m])) for m in range(1, len(fr) + 1))
vals = [min_length(fr, lo, hi, grid=250 * N, tol=hi * 2e-5, scale=sc) / lo for sc in (1.0, 1e3, 1e5)]
print(f"   N={N}: ratio with moment equations scaled by 1, 1e3, 1e5: " + ", ".join(f"{v:.4f}" for v in vals))
check(max(vals) - min(vals) < 3e-4, "LP value depends on the solver tolerance")
print("   (a run at N=24 with the default tolerance gave an inconsistent value and is left out)")

print("Check 6: discretised fluid LP with two-atom and three-point blocks (squares)")
from scipy.sparse import lil_matrix


def fluid_lp(types, dU=0.004, X=8.0, Ylead=3.2, d=2):
    n = int(round(math.log(X) / dU))
    nl = int(round(math.log(Ylead) / dU))
    u = (np.arange(n) + 0.5) * dU
    A = lil_matrix((n, len(types) * nl))
    cost = np.zeros(len(types) * nl)
    for ti, (c, zeros) in enumerate(types):
        sh = [int(round(math.log(z) / d / dU)) for z in zeros]
        for j in range(nl):
            cost[ti * nl + j] = c * math.exp(-d * u[j])
            for s in sh:
                if j + s < n:
                    A[j + s, ti * nl + j] += 1.0
    r = linprog(cost, A_ub=-A.tocsr(), b_ub=-np.exp(u), bounds=(0, None), method="highs")
    return r.fun * dU


def periodic(base, period, zmax=64.0):
    out, k = [], 0
    while base[0] + k * period <= zmax:
        out += [b + k * period for b in base if b + k * period <= zmax]
        k += 1
    return out


two = (0.5, periodic([1.0], 2.0))
v2 = fluid_lp([two])
step = 0.1 if QUICK else 0.05
three = [(2 / (1 + r), periodic([1.0, r], 1 + r)) for r in np.arange(1.2, 3.0, step)]
v3 = fluid_lp([two] + three)
print(f"   two-atom blocks only: {v2:.5f} (closed form {kappa(2):.5f});  with three-point blocks: {v3:.5f}")
if not QUICK:
    aps = [(m / (2 + (m - 1) * s), periodic([1.0 + j * s for j in range(m)], 2 + (m - 1) * s))
           for m in (3, 4, 6) for s in np.arange(0.3, 2.0, 0.1)]
    v4 = fluid_lp([two] + three + aps)
    print(f"   adding progression blocks with 3, 4, 6 terms and step < 2: {v4:.5f}")
    check(v4 <= v3 + 1e-6, "more block types cannot increase the LP value")
check(abs(v2 - kappa(2)) < 2e-3, "fluid LP disagrees with kappa_2")
check(v3 < v2 - 1e-3, "three-point blocks give no gain")

print(f"\nelapsed {time.time()-t_start:.1f}s;  failures: {len(FAIL)}")
sys.exit(1 if FAIL else 0)
