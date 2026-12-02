"""
verify_numeric.py -- numerical checks of the convex-duality statements of the
paper and of the worked examples.  Writes a plain-text report to stdout.
"""
import itertools
import math
import random
import sys

import numpy as np

from mmsum import (D, eta, asymptotic_rank, asymptotic_rank_sum, asymptotic_subrank_sum,
                   legs_log, max_linear_bruteforce, max_linear_slsqp, maximiser,
                   omega_sorted, omega_symmetric, surface_point, value)

ok = True


def check(name, cond, extra=""):
    global ok
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + extra + "]") if extra else ""))
    ok = ok and bool(cond)


random.seed(20261201)
np.random.seed(20261201)

# ---------------------------------------------------------------------------
print("== N1. sorted form = symmetric form (floating point, 10^5 samples)")
worst = 0.0
for _ in range(100000):
    u = [random.uniform(0.0, 5.0) for _ in range(3)]
    if random.random() < 0.1:
        u[random.randrange(3)] = 0.0
    worst = max(worst, abs(omega_sorted(*u) - omega_symmetric(*u)) / (1 + omega_sorted(*u)))
check("N1", worst < 1e-12, f"max relative discrepancy {worst:.2e}")

# ---------------------------------------------------------------------------
print("== N2. Proposition 2.1 (weak duality): <c,a> <= Omega(u) * D(a) for random a, u (10^6 samples)")
worst = -1e9
for _ in range(1000000):
    u = [random.uniform(0.0, 4.0) for _ in range(3)]
    a = [random.expovariate(1.0) for _ in range(3)]
    if random.random() < 0.1:
        a[random.randrange(3)] = 0.0
    c = legs_log(*u)
    lhs = c[0] * a[0] + c[1] * a[1] + c[2] * a[2]
    rhs = omega_sorted(*u) * D(a)
    worst = max(worst, (lhs - rhs) / (1 + rhs))
check("N2", worst < 1e-10, f"max of (lhs-rhs)/(1+rhs) = {worst:.2e}")

# ---------------------------------------------------------------------------
print("== N3. Proposition 2.1 (strong duality): closed-form maximiser attains Omega(u), and D = 1")
worst = 0.0
for _ in range(100000):
    u = [random.uniform(0.01, 4.0) for _ in range(3)]
    a = maximiser(*u)
    c = legs_log(*u)
    val = c[0] * a[0] + c[1] * a[1] + c[2] * a[2]
    worst = max(worst, abs(val - omega_sorted(*u)), abs(D(a) - 1.0))
check("N3", worst < 1e-9, f"max deviation {worst:.2e}")

# ---------------------------------------------------------------------------
print("== N4. independent maximisation over the curved simplex (grid and SLSQP) vs closed form")
worst_g, worst_s = 0.0, 0.0
shapes = [(1, 1, 1), (1, 1, 0.5), (1, 1, 0.75), (1, 1, 2), (1, 2, 2), (2, 2, 2), (1, 2, 3), (1, 1, 0.2),
          (0.3, 1.7, 2.9), (1, 1, 1.5), (5, 1, 1), (1, 0.6, 0.55), (3, 2, 1.3)]
for u in shapes + [tuple(random.uniform(0.1, 3) for _ in range(3)) for _ in range(60)]:
    c = legs_log(*u)
    om = omega_sorted(*u)
    g = max_linear_bruteforce(c, grid=300)
    s = max_linear_slsqp(c)
    worst_g = max(worst_g, (om - g) / om)      # grid can only undershoot
    worst_s = max(worst_s, abs(om - s) / om)
    if g > om * (1 + 1e-12):
        check("N4 grid overshoot at %r" % (u,), False)
check("N4 grid", 0 <= worst_g < 2e-4, f"max relative undershoot of a 300-grid {worst_g:.2e}")
check("N4 SLSQP", worst_s < 1e-6, f"max relative deviation {worst_s:.2e}")

# ---------------------------------------------------------------------------
print("== N5. eta is concave and D is convex (midpoint test, 2*10^5 samples); variational formula for eta")
worst = -1e9
worst_var = 0.0
for _ in range(200000):
    a = np.array([random.expovariate(1.0) for _ in range(3)])
    b = np.array([random.expovariate(1.0) for _ in range(3)])
    m = (a + b) / 2
    worst = max(worst, D(m) - (D(a) + D(b)) / 2)
    # eta(a) = min over the simplex of sum a_i s_i^2, attained at s_i ~ 1/a_i
    s = (1 / a) / np.sum(1 / a)
    worst_var = max(worst_var, abs(float(np.dot(a, s * s)) - eta(a)) / eta(a))
    t = np.random.dirichlet([1, 1, 1])
    if float(np.dot(a, t * t)) < eta(a) * (1 - 1e-12):
        check("N5 variational lower bound violated", False)
check("N5 convexity", worst < 1e-12, f"max of D(mid) - average = {worst:.2e}")
check("N5 variational formula", worst_var < 1e-12, f"max relative deviation {worst_var:.2e}")

# ---------------------------------------------------------------------------
print("== N6. Theorem 3.1(ii): every positive point of {D=1} is the unique maximiser for its own direction")
worst = 0.0
for _ in range(20000):
    w = np.random.dirichlet([1.5, 1.5, 1.5])
    a = surface_point(w[0], w[1])
    c = [1 - wi * wi for wi in (w[0], w[1], 1 - w[0] - w[1])]
    # c = (x+y, y+z, z+x)
    x = (c[0] + c[2] - c[1]) / 2
    y = (c[0] + c[1] - c[2]) / 2
    z = (c[1] + c[2] - c[0]) / 2
    if min(x, y, z) <= 0:
        check("N6 positivity of u", False)
    b = maximiser(x, y, z)
    worst = max(worst, max(abs(ai - bi) for ai, bi in zip(a, b)), abs(omega_sorted(x, y, z) - 1.0))
check("N6", worst < 1e-8, f"max deviation {worst:.2e}")

# ---------------------------------------------------------------------------
print("== N7. consistency with classical rank and border-rank identities  (asymptotic rank <= border rank <= rank)")
known = [((2, 2, 2), 7), ((2, 2, 3), 11), ((2, 3, 3), 15), ((3, 3, 3), 23), ((2, 2, 4), 14)]   # classical rank upper bounds
for (A, B, C), br in known:
    r = asymptotic_rank(A, B, C)
    check(f"N7 <{A},{B},{C}>: predicted asymptotic rank {r:.4f} <= classical rank upper bound {br}"
          f" and >= max flattening {max(A*B, B*C, C*A)}", max(A * B, B * C, C * A) - 1e-9 <= r <= br)
print("   Schoenhage: border rank of <k,1,n> + <1,(k-1)(n-1),1> equals kn+1; formula must not exceed it")
worst = -1e9
for k in range(2, 13):
    for n in range(k, 13):
        v, arg = asymptotic_rank_sum([(k, 1, n), (1, (k - 1) * (n - 1), 1)], grid=120)
        worst = max(worst, v - (k * n + 1))
check("N7 Schoenhage family 2<=k<=n<=12", worst < 1e-7, f"max of formula - (kn+1) = {worst:.2e}")

# ---------------------------------------------------------------------------
print("== N8. worked examples of the exact asymptotic sum formula")


def show(summands, label):
    v, arg = asymptotic_rank_sum(summands)
    indiv = sum((s[3] if len(s) > 3 else 1) * asymptotic_rank(*s[:3]) for s in summands)
    cu = sum((s[3] if len(s) > 3 else 1) * (s[0] * s[1] * s[2]) ** 0.75 for s in summands)
    q = asymptotic_subrank_sum(summands, grid=300)
    print(f"   {label:34s} rank~ = {v:12.6f}   sum of ranks~ = {indiv:12.6f}   "
          f"sum (abc)^(3/4) = {cu:12.6f}   subrank~ = {q:10.6f}   argmax a = ({arg[0]:.4f},{arg[1]:.4f},{arg[2]:.4f})")
    return v, indiv, cu, q


v, i, cu, q = show([(2, 2, 2), (3, 3, 3)], "<2,2,2>+<3,3,3>")
check("N8a square summands are additive", abs(v - i) < 1e-7 and abs(v - (2**2.25 + 3**2.25)) < 1e-7)
v, i, cu, q = show([(2, 2, 2), (2, 2, 4)], "<2,2,2>+<2,2,4>")
check("N8b non-proportional shapes are strictly subadditive, and beat Schoenhage's lower bound",
      cu + 1e-6 < v < i - 1e-6, f"{cu:.6f} < {v:.6f} < {i:.6f}")
v, i, cu, q = show([(2, 2, 4), (4, 2, 2), (2, 4, 2)], "<2,2,4>+<4,2,2>+<2,4,2>")
check("N8c cyclic orbit", cu - 1e-9 <= v <= i + 1e-9)
v, i, cu, q = show([(3, 1, 3), (1, 4, 1)], "<3,1,3>+<1,4,1>  (Schoenhage)")
check("N8d equals 10 = kn+1", abs(v - 10) < 1e-7)
v, i, cu, q = show([(4, 1, 4), (1, 9, 1)], "<4,1,4>+<1,9,1>  (Schoenhage)")
check("N8e equals 17 = kn+1", abs(v - 17) < 1e-7)
v, i, cu, q = show([(2, 2, 2, 5), (1, 1, 1, 7)], "5<2,2,2>+7<1,1,1>")
check("N8f multiplicities", abs(v - (5 * 2**2.25 + 7)) < 1e-7)
v, i, cu, q = show([(2, 3, 5), (5, 2, 3), (4, 4, 4)], "<2,3,5>+<5,2,3>+<4,4,4>")
check("N8g", cu - 1e-9 <= v <= i + 1e-9)
v, i, cu, q = show([(2, 2, 1), (1, 2, 2)], "<2,2,1>+<1,2,2>")
check("N8h equals the largest leg 4+2 = 6", abs(v - 6) < 1e-7)

print("   semisimple algebras:  sum over simple blocks of d^(9/4)")
for name, degs in [("C[S_3]", [1, 1, 2]), ("C[S_4]", [1, 1, 2, 3, 3]), ("C[A_5]", [1, 3, 3, 4, 5]),
                   ("C[Q_8]", [1, 1, 1, 1, 2]), ("M_2 x M_3 x M_5", [2, 3, 5])]:
    v, arg = asymptotic_rank_sum([(d, d, d) for d in degs], grid=120)
    target = sum(d**2.25 for d in degs)
    dim = sum(d * d for d in degs)
    print(f"   {name:18s} dim = {dim:3d}   asymptotic rank = {v:10.5f}   sum d^(9/4) = {target:10.5f}")
    check(f"N8 {name}", abs(v - target) < 1e-6)

# ---------------------------------------------------------------------------
print("== N9. uniquely solvable puzzles: bound m/(m-1)^(3/4) on the strong USP capacity")
vals = {m: m / (m - 1) ** 0.75 for m in range(3, 12)}
for m, val in vals.items():
    print(f"   m = {m:2d}:  {val:.6f}")
best_m = min(vals, key=vals.get)
check("N9 minimum at m = 4 with value 4/3^(3/4)", best_m == 4 and abs(vals[4] - 4 / 3**0.75) < 1e-12,
      f"4/3^(3/4) = {vals[4]:.6f};  conjectured 3/2^(2/3) = {3/2**(2/3):.6f};  known lower bound 2^(2/3) = {2**(2/3):.6f}")

# ---------------------------------------------------------------------------
print("== N10. table of rectangular exponents omega(1,1,kappa) and the extremal point")
for kap in [0.25, 0.5, 0.6, 0.75, 0.9, 1.0, 1.5, 2.0, 3.0]:
    om = omega_sorted(1, 1, kap)
    a = maximiser(1, 1, kap)
    lin = 2 + max(0.0, kap - 0.5) / 2 if kap <= 1 else float("nan")
    closed = 2.0 if kap <= 0.5 else 1 + kap + 1 / (4 * kap)
    print(f"   kappa = {kap:4.2f}   omega = {om:.6f}   closed form = {closed:.6f}   "
          f"chord bound = {lin:.6f}   a = ({a[0]:.4f},{a[1]:.4f},{a[2]:.4f})")
    check(f"N10 kappa={kap}", abs(om - closed) < 1e-12)

print()
print("ALL NUMERIC CHECKS PASSED" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
