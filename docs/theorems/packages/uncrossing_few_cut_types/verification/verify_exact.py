"""
verify_exact.py -- exact (symbolic / rational / high-precision) checks of the
identities used in "Uncrossing wires with few cut types".

Run:  python3 verify_exact.py        (writes exact_report.txt next to this file)
Needs sympy and mpmath.
"""
import itertools
import os
import random
import sys
from fractions import Fraction

import mpmath as mp
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from uncross import full_family, planar_family, block_family, normalize  # noqa: E402

LINES, FAILS = [], []


def check(name, ok, detail=""):
    LINES.append(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  -- {detail}" if detail else ""))
    if not ok:
        FAILS.append(name)


def sym_gram(k):
    G = sp.eye(k)
    for i in range(k):
        for j in range(i + 1, k):
            g = sp.Symbol(f"g{i}{j}", real=True)
            G[i, j] = g
            G[j, i] = g
    return G


def kappa(G, t, eps):
    v = sp.Matrix([e * x for e, x in zip(eps, t)])
    return sp.expand((v.T * G * v)[0, 0])


# E1  mean-square identity: sum over all 2^(k-1) cuts of ||V_eps||^2 = 2^(k-1) sum t_i^2
for k in (2, 3, 4, 5):
    t = sp.symbols(f"t0:{k}", positive=True)
    G = sym_gram(k)
    tot = sum(kappa(G, t, e) for e in full_family(k))
    check(f"E1 mean-square identity, k={k}",
          sp.simplify(tot - 2 ** (k - 1) * sum(x ** 2 for x in t)) == 0)

# E2  the crossing recursion reproduces the quadratic form (k=3, any merge order)
t = sp.symbols("t0:3", positive=True)
G = sym_gram(3)
for order in itertools.permutations(range(3)):
    i, j, l = order
    for s1 in (1, -1):
        for s2 in (1, -1):
            a12sq = t[i] ** 2 + t[j] ** 2 + 2 * s1 * G[i, j] * t[i] * t[j]
            # g * a12 = <V, u_l> = t_i g_il + s1 t_j g_jl
            inner = t[i] * G[i, l] + s1 * t[j] * G[j, l]
            asq = a12sq + t[l] ** 2 + 2 * s2 * inner * t[l]
            eps = [0, 0, 0]
            eps[i], eps[j], eps[l] = 1, s1, s2
            if sp.expand(asq - kappa(G, t, eps)) != 0:
                FAILS.append("E2")
check("E2 crossing recursion equals (eps t)^T G (eps t), k=3, all orders/signs", "E2" not in FAILS)

# E3  two wires: endpoints of the arc and the inequality (t1+t2)^2 <= 2S
t1, t2 = sp.symbols("t1 t2", positive=True)
S = t1 ** 2 + t2 ** 2
check("E3a S + 2 t1 t2 = (t1+t2)^2 and S - 2 t1 t2 = (t1-t2)^2",
      sp.expand(S + 2 * t1 * t2 - (t1 + t2) ** 2) == 0 and sp.expand(S - 2 * t1 * t2 - (t1 - t2) ** 2) == 0)
check("E3b 2S - (t1+t2)^2 = (t1-t2)^2 >= 0", sp.expand(2 * S - (t1 + t2) ** 2 - (t1 - t2) ** 2) == 0)

# E4  planar family: eigenvalues of M = sum_j eps^(j) eps^(j)^T  and the half-circle norms
th = sp.Symbol("theta", real=True)
w = sp.exp(sp.I * th)
lhs = -4 * w / (1 - w) ** 2
val = sp.simplify(sp.simplify(lhs.rewrite(sp.cos)) - 1 / sp.sin(th / 2) ** 2)
ok = val == 0
if not ok:  # fall back to a numerical identity test at many points
    ok = all(abs(complex(sp.N(lhs.subs(th, x) - 1 / sp.sin(sp.Float(x) / 2) ** 2))) < 1e-12
             for x in (0.3, 0.7, 1.1, 2.0, 2.9))
check("E4a -4w/(1-w)^2 = 1/sin^2(theta/2) for w = exp(i theta)", ok)
mp.mp.dps = 40
ok_eig, ok_norm = True, True
for k in range(2, 13):
    fam = planar_family(k)
    M = mp.zeros(k)
    for e in fam:
        for i in range(k):
            for j in range(k):
                M[i, j] += e[i] * e[j]
    # entries k - 2|i-j|
    ok_eig &= all(M[i, j] == k - 2 * abs(i - j) for i in range(k) for j in range(k))
    ev = sorted(mp.eigsy(M, eigvals_only=True))
    pred = sorted(1 / mp.sin((2 * m + 1) * mp.pi / (2 * k)) ** 2 for m in range(k))
    ok_eig &= all(abs(a - b) < mp.mpf(10) ** (-30) for a, b in zip(ev, pred))
    U = [mp.expjpi(mp.mpf(i) / k) for i in range(k)]
    for e in fam:
        nrm = abs(sum(x * u for x, u in zip(e, U)))
        ok_norm &= abs(nrm - 1 / mp.sin(mp.pi / (2 * k))) < mp.mpf(10) ** (-30)
check("E4b M_ij = k-2|i-j| has eigenvalues 1/sin^2((2m+1)pi/2k), k=2..12 (40 digits)", ok_eig)
check("E4c half-circle vectors: every planar cut has ||V|| = 1/sin(pi/2k), k=2..12", ok_norm)

# E5  planar family, k=3: exact primal and dual certificates
G3 = sp.Matrix([[1, sp.Rational(1, 2), sp.Rational(-1, 2)],
                [sp.Rational(1, 2), 1, sp.Rational(1, 2)],
                [sp.Rational(-1, 2), sp.Rational(1, 2), 1]])
# vectors at 0, 60, 120 degrees: g01 = g12 = 1/2, g02 = -1/2
fam3 = planar_family(3)
ones = (1, 1, 1)
kap = [kappa(G3, ones, e) for e in fam3]
other = [e for e in full_family(3) if e not in fam3][0]
check("E5a planar k=3: G psd with unit diagonal", all(v >= 0 for v in G3.eigenvals()))
check("E5b planar k=3: kappa = 4 on the three planar cuts, 0 on the fourth",
      kap == [4, 4, 4] and kappa(G3, ones, other) == 0, f"fourth cut {other}")
Mpi = sp.zeros(3)
for e in fam3:
    v = sp.Matrix(e)
    Mpi += v * v.T / 3
Z = sp.diag(*[sp.Rational(4, 3)] * 3) - Mpi
check("E5c planar k=3 dual: Diag(4/3) - M_pi is psd of rank one, sum(y) = 4",
      Z.rank() == 1 and all(v >= 0 for v in Z.eigenvals()))

# E6  planar family, k=4: the explicit scheme
r2 = sp.sqrt(2)
leaf_sq = sp.expand((r2 + 1) ** 2 + 1)
check("E6a planar k=4 scheme: leaf exponent^2 = (sqrt2+1)^2 + 1 = 4 + 2 sqrt2", sp.simplify(leaf_sq - (4 + 2 * r2)) == 0)
check("E6b 1/sin^2(pi/8) = 4 + 2 sqrt2", sp.simplify(1 / sp.sin(sp.pi / 8) ** 2 - (4 + 2 * r2)) == 0)
leaves = {normalize(e) for e in [(1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, -1), (1, -1, -1, -1)]}
check("E6c planar k=4 scheme: its four leaf patterns are exactly the planar cuts", leaves == set(planar_family(4)))
# the two ties in the scheme are between parallel vectors (octagon directions)
c = lambda m: sp.cos(m * sp.pi / 4)
s = lambda m: sp.sin(m * sp.pi / 4)
par1 = sp.simplify((c(0) + c(2)) * s(1) - (s(0) + s(2)) * c(1))          # u0+u2 || u1
par2 = sp.simplify((c(0) - c(2)) * (-s(3)) - (s(0) - s(2)) * (-c(3)))    # u0-u2 || -u3
dot1 = sp.simplify((c(0) + c(2)) * c(1) + (s(0) + s(2)) * s(1))
dot2 = sp.simplify((c(0) - c(2)) * (-c(3)) + (s(0) - s(2)) * (-s(3)))
perp1 = sp.simplify((c(0) + c(1) + c(2)) * c(3) + (s(0) + s(1) + s(2)) * s(3))   # (u0+u1+u2) . u3 = 0
perp2 = sp.simplify((c(0) - c(2) - c(3)) * c(1) + (s(0) - s(2) - s(3)) * s(1))   # (u0-u2-u3) . u1 = 0
check("E6d planar k=4 scheme: both ties are parallel and both final crossings orthogonal",
      par1 == 0 and par2 == 0 and dot1 > 0 and dot2 > 0 and perp1 == 0 and perp2 == 0)

# E7  uniform distribution on the full family gives M_pi = Diag(t^2); block version
for k in (2, 3, 4, 5):
    t = sp.symbols(f"t0:{k}", positive=True)
    fam = full_family(k)
    M = sp.zeros(k)
    for e in fam:
        v = sp.Matrix([a * b for a, b in zip(e, t)])
        M += v * v.T / len(fam)
    check(f"E7a full family, uniform pi: M_pi = Diag(t_i^2), k={k}",
          sp.simplify(M - sp.diag(*[x ** 2 for x in t])) == sp.zeros(k))
t = sp.symbols("t0:5", positive=True)
blocks = [[0, 3], [1], [2, 4]]
fam = block_family(blocks, 5)
M = sp.zeros(5)
for e in fam:
    v = sp.Matrix([a * b for a, b in zip(e, t)])
    M += v * v.T / len(fam)
Y = sp.zeros(5)                      # dual point y_i = t_i * tau_{block(i)}
tau = {i: sum(t[j] for j in b) for b in blocks for i in b}
for i in range(5):
    Y[i, i] = t[i] * tau[i]
Zs = Y - M
# Diag(y) - M_pi is block diagonal; on a block it is Diag(t_i tau) - t t^T, psd since
# x^T(.)x = sum_{i<j} t_i t_j (x_i - x_j)^2 ; check that identity symbolically
x = sp.symbols("x0:5", real=True)
xv = sp.Matrix(x)
quad = sp.expand((xv.T * Zs * xv)[0, 0])
target = sum(t[i] * t[j] * (x[i] - x[j]) ** 2 for b in blocks for i in b for j in b if i < j)
check("E7b block family: x^T(Diag(t_i tau_B) - M_pi)x = sum_{i<j in block} t_i t_j (x_i-x_j)^2, sum(y) = sum tau_B^2",
      sp.expand(quad - target) == 0 and sp.expand(sum(Y[i, i] for i in range(5)) - sum(sum(t[j] for j in b) ** 2 for b in blocks)) == 0)

# E8  the distance estimate used in the proof of Theorem 5.1
random.seed(1)
ok = True
for _ in range(20000):
    eta = Fraction(random.randint(1, 50), random.randint(1, 50))
    R = eta + Fraction(random.randint(1, 500), random.randint(1, 50))
    cc = Fraction(random.randint(-1000, 1000), 1000)
    lhs_sq = R * R - 2 * R * eta * cc + eta * eta
    rhs = R - eta * cc + eta * eta / (2 * (R - eta))
    ok &= rhs > 0 and rhs * rhs >= lhs_sq
check("E8a sqrt(R^2 - 2 R eta c + eta^2) <= R - eta c + eta^2/(2(R-eta)), 20000 rational samples", ok)
Rs, es, cs = sp.symbols("R eta c", real=True)
a_, e_ = Rs - es * cs, es ** 2 / (2 * (Rs - es))
diff = sp.expand((a_ + e_) ** 2 - (Rs ** 2 - 2 * Rs * es * cs + es ** 2) - (e_ ** 2 + es ** 2 * cs ** 2) - (2 * a_ * e_ - es ** 2))
check("E8b (a+e)^2 - |.|^2 = e^2 + eta^2 c^2 + (2 a e - eta^2), a = R - eta c, e = eta^2/(2(R-eta))", sp.simplify(diff) == 0)
gam, tau_ = sp.symbols("gamma tau", positive=True)
check("E8c with eta = 1, R = 1 + tau/gamma:  -2 gamma + tau/(R-1) = -gamma",
      sp.simplify(-2 * gam + tau_ / ((1 + tau_ / gam) - 1) + gam) == 0)

# E9  two wires: the two descriptions of the region agree on a rational grid
ok = True
for (a, b) in ((1, 1), (1, 2), (3, 2), (5, 1)):
    S_ = a * a + b * b
    for i in range(0, 41):
        for j in range(0, 41):
            rp, rm = Fraction(i * (a + b), 32), Fraction(j * (a + b), 32)
            region = rp >= a + b or rm >= a + b or rp * rp + rm * rm >= 2 * S_
            # excluded iff some g in [-1,1] has rp^2 < S + 2gab and rm^2 < S - 2gab
            lo = max(Fraction(-1), (rp * rp - S_) / (2 * a * b))
            hi = min(Fraction(1), (S_ - rm * rm) / (2 * a * b))
            excluded = lo < hi
            ok &= (region != excluded)
check("E9 two-wire region: {achievable by a two-term crossing or trivially} = complement of {excluded by the vector obstruction}", ok)

# E10 partial separation: uniform pi on patterns supported on a set A gives Diag(t_i^2 1_A)
t = sp.symbols("t0:4", positive=True)
A = (1, 3)
fam = [e for e in itertools.product((1, 0, -1), repeat=4)
       if all((e[i] != 0) == (i in A) for i in range(4)) and normalize(e) == e]
M = sp.zeros(4)
for e in fam:
    v = sp.Matrix([a * b for a, b in zip(e, t)])
    M += v * v.T / len(fam)
check("E10 patterns supported on A, uniform pi: M_pi = Diag(t_i^2 1_{i in A})",
      sp.simplify(M - sp.diag(0, t[1] ** 2, 0, t[3] ** 2)) == sp.zeros(4))


# E11 Sylvester rows are pairwise orthogonal; uniform pi gives M_pi = Diag(t^2)
from uncross import sylvester_family  # noqa: E402
ok = True
for m in (1, 2, 3, 4):
    fam = sylvester_family(m)
    k = 2 ** m
    ok &= len(set(fam)) == k
    ok &= all(sum(a * b for a, b in zip(e, f)) == 0 for e in fam for f in fam if e != f)
    if m <= 3:
        t = sp.symbols(f"t0:{k}", positive=True)
        M = sp.zeros(k)
        for e in fam:
            v = sp.Matrix([a * b for a, b in zip(e, t)])
            M += v * v.T / k
        ok &= sp.simplify(M - sp.diag(*[x ** 2 for x in t])) == sp.zeros(k)
check("E11 Sylvester family: 2^m pairwise orthogonal patterns, M_pi = Diag(t_i^2) (m<=4)", ok)

# E12 three orthogonal patterns of four wires: Phi = 16/3 (dual certificate)
rows = [(1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1)]
M = sp.zeros(4)
for e in rows:
    v = sp.Matrix(e)
    M += v * v.T / 3
ev = M.eigenvals()
check("E12 three orthogonal patterns: M_pi has eigenvalues 4/3 (x3) and 0, so Phi <= 4*4/3 = 16/3",
      ev == {sp.Rational(4, 3): 3, 0: 1})

# E13 the three-type strategy: (sqrt P + sqrt R)^2 <= 2(P+R), and max_c min(4+c, 8-2c) = 16/3
P, Rr = sp.symbols("P R", positive=True)
check("E13a 2(P+R) - (sqrt P + sqrt R)^2 = (sqrt P - sqrt R)^2",
      sp.simplify(2 * (P + Rr) - (sp.sqrt(P) + sp.sqrt(Rr)) ** 2 - (sp.sqrt(P) - sp.sqrt(Rr)) ** 2) == 0)
c_ = sp.Symbol("c", real=True)
sol = sp.solve(sp.Eq(4 + c_, 8 - 2 * c_), c_)
check("E13b 4 + c = 8 - 2c at c = 4/3, common value 16/3", sol == [sp.Rational(4, 3)] and 4 + sol[0] == sp.Rational(16, 3))

# E14 the five-type class: algebra of the saddle point and an explicit vector certificate
a0 = (sp.sqrt(10) - sp.sqrt(2)) / 2
v5 = 3 + sp.sqrt(5)
check("E14a a0 = (sqrt10 - sqrt2)/2: a0^2 + sqrt2 a0 = 2, (a0 + sqrt2)^2 = 6 - a0^2 = 3 + sqrt5",
      sp.simplify(a0 ** 2 + sp.sqrt(2) * a0 - 2) == 0 and sp.simplify((a0 + sp.sqrt(2)) ** 2 - v5) == 0
      and sp.simplify(6 - a0 ** 2 - v5) == 0)
cc = sp.sqrt((1 + sp.sqrt(5)) / 4)
ss = sp.sqrt(1 - cc ** 2)
U = [sp.Matrix([cc, ss, 0]), sp.Matrix([cc, -ss, 0]),
     sp.Matrix([0, 1 / sp.sqrt(2), 1 / sp.sqrt(2)]), sp.Matrix([0, 1 / sp.sqrt(2), -1 / sp.sqrt(2)])]
fam5 = [(1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1), (1, -1, 1, 1)]
ok = all(sp.simplify(u.dot(u) - 1) == 0 for u in U)
for e in fam5:
    V = sum((x * u for x, u in zip(e, U)), sp.zeros(3, 1))
    ok &= abs(sp.N(V.dot(V) - v5, 40)) < sp.Float(10) ** (-30) and sp.simplify(sp.nsimplify(sp.expand(V.dot(V))) - v5) == 0
check("E14b explicit unit vectors with ||V_eps||^2 = 3 + sqrt5 on the five patterns of the class", ok)

# E15 the class {++++, +++-, ++-+}: vector certificate for (1 + sqrt3)^2
w_ = sp.sqrt(3) - 1
h_ = sp.sqrt(1 - w_ ** 2 / 4)
U = [sp.Matrix([1, 0]), sp.Matrix([1, 0]), sp.Matrix([w_ / 2, h_]), sp.Matrix([w_ / 2, -h_])]
ok = True
for e in [(1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1)]:
    V = sum((x * u for x, u in zip(e, U)), sp.zeros(2, 1))
    ok &= sp.simplify(V.dot(V) - (1 + sp.sqrt(3)) ** 2) == 0
check("E15 explicit unit vectors with ||V_eps||^2 = (1 + sqrt3)^2 on ++++, +++-, ++-+", ok)

# E16 three wires: no three patterns carry a weighted orthogonal array of strength two
ok = True
for drop in range(4):
    fam = [e for i, e in enumerate(full_family(3)) if i != drop]
    A = sp.Matrix([[e[i] * e[j] for e in fam] for i in range(3) for j in range(i + 1, 3)])
    ok &= A.rank() == 3
check("E16 k=3: for any three patterns the equations sum_eps pi_eps eps_i eps_j = 0 force pi = 0", ok)

report = "\n".join(LINES) + f"\n\n{len(LINES) - len(FAILS)} of {len(LINES)} checks passed.\n"
with open(os.path.join(HERE, "exact_report.txt"), "w") as f:
    f.write(report)
print(report)
if FAILS:
    raise SystemExit(1)
