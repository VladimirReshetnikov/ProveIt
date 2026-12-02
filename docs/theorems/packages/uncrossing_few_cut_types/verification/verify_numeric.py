"""
verify_numeric.py -- numerical checks for "Uncrossing wires with few cut types".

Run:  python3 verify_numeric.py
Writes numeric_report.txt, bounds_table.csv and four_wire_atlas.csv next to this file.
Needs numpy and cvxpy (with the Clarabel solver).  Runtime: about one minute.
"""
import cmath
import csv
import itertools
import math
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from uncross import (PieceGame, four_wire_classes, sylvester_family,  # noqa: E402
                     best_scheme, block_family, caterpillar_recursion, certified_lower,  # noqa: E402
                     certified_upper, eval_scheme, even_family, fermion_counts, full_family,
                     normalize, planar_family, random_units, sdp_dual, sdp_primal,
                     separating_at_least, two_wire_achievable, two_wire_excluded_by_vectors,
                     vector_exponents, vector_sum)

rng = np.random.default_rng(20261201)
LINES, FAILS, TABLE = [], [], []


def check(name, ok, detail=""):
    LINES.append(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  -- {detail}" if detail else ""))
    if not ok:
        FAILS.append(name)


def note(s):
    LINES.append("       " + s)


# N1  vector model: the crossing recursion reproduces ||sum eps_i t_i u_i|| -------------------
worst = 0.0
for _ in range(400):
    k = int(rng.integers(2, 7))
    t = rng.uniform(0.1, 3.0, k)
    U = random_units(k, int(rng.integers(1, k + 1)), rng)
    order = list(rng.permutation(k))
    rec = caterpillar_recursion(t, U, order)
    vec = vector_exponents(t, U, full_family(k))
    worst = max(worst, max(abs(rec[e] - vec[e]) for e in vec))
check("N1 crossing recursion = vector exponents (400 random instances, k<=6, random orders)", worst < 1e-7,
      f"max deviation {worst:.2e}")

# N2  mean-square identity ------------------------------------------------------------------
worst = 0.0
for _ in range(200):
    k = int(rng.integers(2, 8))
    t = rng.uniform(0.1, 3.0, k)
    U = random_units(k, k, rng)
    vec = vector_exponents(t, U, full_family(k))
    worst = max(worst, abs(np.mean([a * a for a in vec.values()]) - float(t @ t)))
check("N2 mean over all cuts of ||V_eps||^2 equals sum t_i^2 (200 random instances)", worst < 1e-9,
      f"max deviation {worst:.2e}")

# N3  Proposition 5.2: the star factorisation never beats the vector bound ------------------
#     cost_c(p,q) - target >= -<V_c, p-q> + rho ||p-q||  for every placement and all centres
worst = np.inf
for _ in range(20000):
    k = int(rng.integers(2, 6))
    d = int(rng.integers(1, 5))
    t = rng.uniform(0.1, 2.0, k)
    Xp, Xm = rng.normal(size=(k, d)) * 3, rng.normal(size=(k, d)) * 3
    eps = rng.integers(-1, 2, k)
    p, q = rng.normal(size=d) * 3, rng.normal(size=d) * 3
    U = (Xp - Xm) / np.linalg.norm(Xp - Xm, axis=1, keepdims=True)
    V = vector_sum(t, U, eps)
    excess = 0.0
    for i in range(k):
        if eps[i] == 1:
            c = np.linalg.norm(Xp[i] - p) + np.linalg.norm(Xm[i] - q)
        elif eps[i] == -1:
            c = np.linalg.norm(Xp[i] - q) + np.linalg.norm(Xm[i] - p)
        else:
            c = np.linalg.norm(Xp[i] - p) + np.linalg.norm(Xm[i] - p)
        excess += t[i] * (c - np.linalg.norm(Xp[i] - Xm[i]))
    worst = min(worst, excess + float(V @ (p - q)))
check("N3 star cost - target >= -<V_c, p-q> for random placements, cuts and centres (20000 samples)",
      worst > -1e-9, f"min slack {worst:.2e}")

# N4  the placement in the proof of Theorem 5.1: the explicit estimate ------------------------------------------
worst = np.inf
for _ in range(20000):
    k = int(rng.integers(2, 6))
    t = rng.uniform(0.1, 2.0, k)
    U = random_units(k, k, rng)
    eps = rng.choice([-1, 1], k)
    V = vector_sum(t, U, eps)
    z = V / np.linalg.norm(V)
    eta = rng.uniform(0.1, 2.0)
    R = eta + rng.uniform(0.1, 30.0)
    cost = sum(2 * t[i] * np.linalg.norm(R * U[i] - eps[i] * eta * z) for i in range(k))
    bound = 2 * R * t.sum() - 2 * eta * np.linalg.norm(V) + t.sum() * eta ** 2 / (R - eta)
    worst = min(worst, bound - cost)
check("N4 terminal cost <= 2R sum t - 2 eta ||V|| + (sum t) eta^2/(R-eta) (20000 samples)", worst > -1e-9,
      f"min slack {worst:.2e}")

# N5  SDP values: certified primal and dual points, closed forms -----------------------------


def sdp_bracket(t, fam, w=None):
    mu, G, _ = sdp_primal(t, fam, w)
    lo, _ = certified_lower(t, fam, G, w)
    _, pi, y = sdp_dual(t, fam, w)
    hi, _, _ = certified_upper(t, fam, pi, y, w)
    return lo, hi


def scheme_value(t, fam, w=None, bisect=22):
    val, sch = best_scheme(t, fam, w, bisect)
    ev = eval_scheme(t, sch)                      # independent replay of the scheme
    ww = dict(zip([normalize(e) for e in fam], w or [1.0] * len(fam)))
    assert set(ev) <= set(ww), "scheme produced a cut outside the family"
    return max(a * a / ww[e] for e, a in ev.items()), sch


def row(name, t, fam, closed=None, do_scheme=True, bisect=22, expect_tight=None):
    t0 = time.time()
    lo, hi = sdp_bracket(t, fam)
    ub = None
    if do_scheme:
        ub, _ = scheme_value(t, fam, bisect=bisect)
    TABLE.append(dict(family=name, t=" ".join(f"{x:g}" for x in t), cuts=len(fam),
                      sdp_lower=f"{lo:.8f}", sdp_upper=f"{hi:.8f}",
                      rho_lower=f"{math.sqrt(lo):.6f}",
                      rho_scheme="" if ub is None else f"{math.sqrt(ub):.6f}",
                      closed_form="" if closed is None else f"{closed:.6f}",
                      seconds=f"{time.time() - t0:.1f}"))
    ok = hi - lo < 1e-5 * max(1.0, hi)
    if closed is not None:
        ok &= abs(math.sqrt(lo) - closed) < 1e-5 * max(1.0, closed)
    if expect_tight is True:
        ok &= ub is not None and abs(math.sqrt(ub) - math.sqrt(lo)) < 2e-5 * max(1.0, math.sqrt(lo))
    if expect_tight is False:
        ok &= ub is not None and math.sqrt(ub) > math.sqrt(lo) + 1e-4
    detail = f"SDP in [{lo:.6f}, {hi:.6f}], rho_lower={math.sqrt(lo):.6f}"
    if ub is not None:
        detail += f", best scheme rho={math.sqrt(ub):.6f}"
    if closed is not None:
        detail += f", closed form {closed:.6f}"
    check(f"N5 {name}, t=({', '.join(f'{x:g}' for x in t)})", ok, detail)
    return lo, ub


# exact cases: fusion scheme = SDP = closed form
for k in (2, 3, 4):
    row(f"full family k={k}", [1.0] * k, full_family(k), closed=math.sqrt(k), expect_tight=True)
row("full family k=3", [1.0, 2.0, 3.0], full_family(3), closed=math.sqrt(14), expect_tight=True)
row("full family k=4", [0.5, 1.0, 1.5, 2.5], full_family(4), closed=math.sqrt(0.25 + 1 + 2.25 + 6.25), expect_tight=True)
row("block family {0,1}{2}{3}", [1.0, 2.0, 1.5, 0.5], block_family([[0, 1], [2], [3]], 4),
    closed=math.sqrt(9 + 2.25 + 0.25), expect_tight=True)
for k in (2, 3, 4):
    row(f"planar family k={k}", [1.0] * k, planar_family(k), closed=1 / math.sin(math.pi / (2 * k)), expect_tight=True)
# composition law: planar_3 * single wire  (cuts (eps_A, +-))
fam = [e + (s,) for e in planar_family(3) for s in (1, -1)]
row("planar_3 * wire", [1.0, 1.0, 1.0, 1.5], fam, closed=math.sqrt(4 + 2.25), expect_tight=True)
# SDP closed forms without scheme search
for k in (5, 6, 8, 10):
    row(f"planar family k={k}", [1.0] * k, planar_family(k), closed=1 / math.sin(math.pi / (2 * k)), do_scheme=False)
t5 = [0.6, 0.8, 1.0, 1.7, 2.0]
for a in (1, 2, 3, 4, 5):
    row(f"cuts separating >= {a} of 5 wires", t5, separating_at_least(5, a),
        closed=math.sqrt(sum(x * x for x in sorted(t5)[:a])), do_scheme=False)
# cases with a gap between the SDP bound and the best scheme found
row("planar family k=5", [1.0] * 5, planar_family(5), closed=1 / math.sin(math.pi / 10), bisect=16, expect_tight=False)
row("even family k=4", [1.0] * 4, even_family(4), closed=2.0, expect_tight=False)
row("three cuts of three wires", [1.0, 0.7, 0.4], [(1, 1, 1), (1, 1, -1), (1, -1, 1)], expect_tight=False)
row("planar family k=3 (unequal)", [1.0, 2.0, 1.5], planar_family(3), expect_tight=False)

# N6  general inequalities: SDP >= max(||t||_2^2, ||t||_1^2/m) for fully separating families
worst = np.inf
for _ in range(60):
    k = int(rng.integers(2, 6))
    t = list(rng.uniform(0.2, 2.0, k))
    full = full_family(k)
    m = int(rng.integers(1, len(full) + 1))
    fam = [full[i] for i in rng.choice(len(full), m, replace=False)]
    lo, hi = sdp_bracket(t, fam)
    worst = min(worst, hi - max(sum(x * x for x in t), sum(t) ** 2 / m))
check("N6 SDP(E) >= max(sum t^2, (sum t)^2/|E|) on 60 random families of fully separating cuts", worst > -1e-6,
      f"min slack {worst:.2e}")

# N7  composition law for the SDP value on random pairs of families ---------------------------
worst = 0.0
for _ in range(25):
    kA, kB = int(rng.integers(2, 4)), int(rng.integers(1, 4))
    tA, tB = list(rng.uniform(0.3, 2, kA)), list(rng.uniform(0.3, 2, kB))
    fA, fB = full_family(kA), full_family(kB)
    famA = [fA[i] for i in rng.choice(len(fA), int(rng.integers(1, len(fA) + 1)), replace=False)]
    famB = [fB[i] for i in rng.choice(len(fB), int(rng.integers(1, len(fB) + 1)), replace=False)]
    star = sorted({normalize(a + tuple(s * x for x in b)) for a in famA for b in famB for s in (1, -1)})
    la, ha = sdp_bracket(tA, famA)
    lb, hb = sdp_bracket(tB, famB)
    ls, hs = sdp_bracket(tA + tB, star)
    worst = max(worst, abs(ls - la - lb))
check("N7 SDP(E_A * E_B) = SDP(E_A) + SDP(E_B) on 25 random pairs", worst < 1e-5, f"max deviation {worst:.2e}")

# N8  two wires: region membership agrees with the vector obstruction ------------------------
bad = 0
for _ in range(4000):
    t1, t2 = rng.uniform(0.2, 2.0, 2)
    rp, rm = rng.uniform(0, 1.2 * (t1 + t2), 2)
    S = t1 * t1 + t2 * t2
    margin = min(abs(rp - t1 - t2), abs(rm - t1 - t2), abs(rp * rp + rm * rm - 2 * S))
    if margin < 1e-3:
        continue
    bad += two_wire_achievable(t1, t2, rp, rm) == two_wire_excluded_by_vectors(t1, t2, rp, rm)
check("N8 two wires: achievable region = complement of the excluded set (4000 random points)", bad == 0)

# N9  lossless schemes for the planar family with equally spaced directions ------------------


def lossless_planar(k):
    """Is there a scheme all of whose ties are between parallel vectors, for the
    half-circle configuration u_j = exp(i pi j / k) and the planar family?"""
    n2 = 2 * k
    dirs = [cmath.exp(1j * math.pi * i / k) for i in range(n2)]
    windows = [frozenset((j + i) % n2 for i in range(k)) for j in range(n2)]
    flip = lambda g: frozenset((v + k) % n2 for v in g)
    canon = lambda g: min(g, flip(g), key=lambda s: sorted(s))
    feas_memo, memo = {}, {}

    def feasible(state):
        r = feas_memo.get(state)
        if r is None:
            r = any(all(g <= w or flip(g) <= w for g in state) for w in windows)
            feas_memo[state] = r
        return r

    def solve(state):
        if state in memo:
            return memo[state]
        if len(state) == 1:
            memo[state] = True
            return True
        res = False
        gs = sorted(state, key=lambda s: sorted(s))
        for a in range(len(gs)):
            for b in range(a + 1, len(gs)):
                g, h = gs[a], gs[b]
                rest = state - {g, h}
                kids = [frozenset(rest | {canon(g | hh)}) for hh in (h, flip(h))]
                fz = [feasible(s) for s in kids]
                vg, vh = sum(dirs[v] for v in g), sum(dirs[v] for v in h)
                cr = vg.real * vh.imag - vg.imag * vh.real
                dt = vg.real * vh.real + vg.imag * vh.imag
                if abs(cr) < 1e-9:
                    idx = 0 if dt > 0 else 1
                    if fz[idx] and solve(kids[idx]):
                        res = True
                if not res and fz[0] and fz[1] and solve(kids[0]) and solve(kids[1]):
                    res = True
                if res:
                    break
            if res:
                break
        memo[state] = res
        return res

    return solve(frozenset(frozenset([i]) for i in range(k)))


found = {k: lossless_planar(k) for k in range(2, 9)}
check("N9 lossless planar schemes exist for k = 2, 3, 4 and for no k in 5..8 (exhaustive search)",
      [k for k, v in found.items() if v] == [2, 3, 4], str(found))

# N10 fermion state counts behind the imported crossing theorem ------------------------------
D = fermion_counts(6000)
c = math.pi / (math.sqrt(3) * math.log(2))
ratios = {H: math.log2(D[H]) / math.sqrt(H) for H in (100, 400, 1600, 6000)}
check("N10a log2 D(H) / sqrt(H) increases towards c = pi/(sqrt3 ln2) = 2.6166",
      all(ratios[a] < ratios[b] < c for a, b in ((100, 400), (400, 1600), (1600, 6000))) and c - ratios[6000] < 0.12,
      ", ".join(f"H={H}: {r:.4f}" for H, r in ratios.items()))
sav = {H: math.log2(D[2 * H]) / (2 * math.log2(D[H])) for H in (50, 200, 800, 3000)}
check("N10b two equal wires: log2 D(2H) / (2 log2 D(H)) tends to 1/sqrt2 = 0.7071",
      abs(sav[3000] - 1 / math.sqrt(2)) < 0.02 and all(abs(sav[a] - 2 ** -0.5) > abs(sav[b] - 2 ** -0.5) for a, b in ((50, 200), (200, 800), (800, 3000))),
      ", ".join(f"H={H}: {r:.4f}" for H, r in sav.items()))
sav3 = {H: math.log2(D[3 * H]) / (3 * math.log2(D[H])) for H in (50, 200, 800, 2000)}
check("N10c three equal wires: log2 D(3H) / (3 log2 D(H)) tends to 1/sqrt3 = 0.5774",
      abs(sav3[2000] - 3 ** -0.5) < 0.02, ", ".join(f"H={H}: {r:.4f}" for H, r in sav3.items()))


# N11 explicit piece strategies, evaluated by brute force over the adversarial parameters ---------
g = np.linspace(-2, 2, 1201)
s1, s2 = np.meshgrid(g, g, indexing="ij")
val_even = np.max(4 - np.abs(s1 + s2))
val_three = np.max(np.minimum(4 + s1 + s2, (np.sqrt(2 - s1) + np.sqrt(2 - s2)) ** 2))
val_five = np.max(np.minimum(4 + s1 - np.abs(s2), (np.sqrt(2 - s1) + np.sqrt(2 + s2)) ** 2))
check("N11a even patterns of four wires: strategy value 4 (grid 1201^2)", abs(val_even - 4) < 1e-9, f"{val_even:.6f}")
check("N11b three orthogonal patterns: strategy value 16/3", abs(val_three - 16 / 3) < 2e-3 and val_three <= 16 / 3 + 1e-9,
      f"{val_three:.6f} vs {16/3:.6f}")
check("N11c five-type class: strategy value 3 + sqrt5", abs(val_five - (3 + 5 ** 0.5)) < 2e-3 and val_five <= 3 + 5 ** 0.5 + 1e-9,
      f"{val_five:.6f} vs {3 + 5 ** 0.5:.6f}")

# N12 Sylvester families: Phi = sum t^2; orthogonal patterns: Phi = k^2/m ----------------------------
worst = 0.0
for m in (1, 2, 3):
    k = 2 ** m
    t = list(rng.uniform(0.3, 2.0, k))
    lo, hi = sdp_bracket(t, sylvester_family(m))
    worst = max(worst, abs(lo - sum(x * x for x in t)), hi - lo)
check("N12a Phi(Sylvester family, t) = sum t_i^2 for k = 2, 4, 8 and random t", worst < 1e-5, f"max deviation {worst:.2e}")
worst = 0.0
for m, trials in ((2, 6), (3, 12)):
    k = 2 ** m
    fam = sylvester_family(m)
    for _ in range(trials):
        r = int(rng.integers(1, k + 1))
        sub = [fam[i] for i in rng.choice(k, r, replace=False)]
        lo, hi = sdp_bracket([1.0] * k, sub)
        worst = max(worst, abs(lo - k * k / r), hi - lo)
check("N12b Phi(r orthogonal patterns of k equal wires) = k^2/r (k = 4, 8; random subsets)", worst < 1e-5,
      f"max deviation {worst:.2e}")
ok = True
for m in (2, 3):
    k = 2 ** m
    fam = sylvester_family(m)
    for i in range(k):
        lo, hi = sdp_bracket([1.0] * k, fam[:i] + fam[i + 1:])
        ok &= lo > k + 1e-3
check("N12c dropping any pattern from the Sylvester family raises Phi above k (k = 4, 8)", ok)

# N13 the four-wire atlas -----------------------------------------------------------------------------
r3, r5 = 3 ** 0.5, 5 ** 0.5
PROVEN = {  # class representative (sorted patterns) -> (exponent, how)
    1: (4.0, "one term"), 2: (10 ** 0.5, "blocks 3+1"), 3: (8 ** 0.5, "blocks 2+2"),
    4: (1 + r3, "fusion scheme"), 5: (4 / r3, "pieces (Prop 6.1)"), 6: (6 ** 0.5, "blocks 2+1+1"),
    7: (None, "open"), 8: ((4 + 2 * 2 ** 0.5) ** 0.5, "fusion scheme"), 9: (2.0, "pieces (Thm 1.2)"),
    10: ((3 + r5) ** 0.5, "pieces (Prop 6.2)"), 11: (2.0, "contains class 9"), 12: (r5, "composition"),
    13: (2.0, "contains class 9"), 14: (2.0, "contains class 9"), 15: (2.0, "all cuts"),
}
ATLAS = []
ok = True
for num, (fam, size) in enumerate(four_wire_classes(), start=1):
    lo, hi = sdp_bracket([1.0] * 4, fam)
    fus, _ = scheme_value([1.0] * 4, fam)
    game = PieceGame([1.0] * 4, fam, grid=9, refine=3).run()
    proven, how = PROVEN[num]
    pats = " ".join("".join("+" if x > 0 else "-" for x in e) for e in fam)
    ATLAS.append(dict(cls=num, types=len(fam), orbit=size, patterns=pats, lower=f"{math.sqrt(lo):.6f}",
                      fusion=f"{math.sqrt(fus):.6f}", piece_game_estimate=f"{math.sqrt(game):.6f}",
                      exact="" if proven is None else f"{proven:.6f}", how=how))
    ok &= hi - lo < 1e-5
    if proven is not None:
        ok &= abs(math.sqrt(lo) - proven) < 1e-5            # lower bound = proven value
        ok &= game <= proven ** 2 + 1e-6 and game >= proven ** 2 - 0.02
        ok &= fus >= proven ** 2 - 1e-6
    else:
        ok &= abs(math.sqrt(lo) - (1 + 13 ** 0.5) / 2) < 1e-5 and game <= 16 / 3 + 1e-6
check("N13 four-wire atlas: 15 classes; SDP bound equals the proven exponent in 14 classes; "
      "open class between (1+sqrt13)/2 and 4/sqrt3", ok and len(ATLAS) == 15,
      "classes exact by fusion schemes alone: " + str(sum(1 for a in ATLAS if a["exact"] and abs(float(a["fusion"]) - float(a["exact"])) < 1e-4)))
with open(os.path.join(HERE, "four_wire_atlas.csv"), "w", newline="") as f:
    wr = csv.DictWriter(f, fieldnames=list(ATLAS[0].keys()))
    wr.writeheader()
    wr.writerows(ATLAS)

report = "\n".join(LINES) + f"\n\n{len([l for l in LINES if l.startswith('[')]) - len(FAILS)} of " \
         f"{len([l for l in LINES if l.startswith('[')])} checks passed.\n"
with open(os.path.join(HERE, "numeric_report.txt"), "w") as f:
    f.write(report)
with open(os.path.join(HERE, "bounds_table.csv"), "w", newline="") as f:
    wr = csv.DictWriter(f, fieldnames=list(TABLE[0].keys()))
    wr.writeheader()
    wr.writerows(TABLE)
print(report)
if FAILS:
    raise SystemExit(1)
