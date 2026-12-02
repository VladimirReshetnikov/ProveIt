#!/usr/bin/env python3
"""
Census of real quadratic fields of extended Richaud-Degert type with small
class number (Theorem 1.4 of the paper, the finite part of Theorem 1.3).

A squarefree d > 1 is of ERD type if d = n^2 + r with n >= 1, r != 0, r | 4n.
(The divisors with |r| > n are r = +-2n, +-4n, +-4n/3; the first two give
nothing new, the last is the usual extra case.)  D is the discriminant of
Q(sqrt d): D = d if d = 1 mod 4, else 4d.

The script enumerates every pair (n, r) with D < BOUND and proves h(d) > H for
all of them except an explicit list, for which it computes h(d) exactly.

Step 1 (filter, Lemma 2.2 / Corollary 2.3 of the paper; exact integer tests).
    eta = (n + sqrt d)^2 / |r| is a unit > 1 with eta + 1/eta + 2 = T,
    T = 4 n^2/|r| + 2 + 2 sgn(r).  If p splits and the class of a prime above
    p has order j, then  x^2 - D y^2 = +-4 p^j  has a solution with
    1 <= y <= sqrt(p^j T / D) and (x + y sqrt D)/2 not divisible by p (for
    odd p this means p does not divide y).  If no such solution exists for
    j = 1..H, then that class has order > H and h(d) > H.  The pair is then
    discarded.
    The test is applied to every pair, whether or not d is squarefree; it is
    only *used* for squarefree d, and a pair that is not discarded is kept.

Step 2 (survivors).  Non-squarefree d are dropped (they are not of ERD type).
    For the others h(d) is computed exactly as the number of cycles of the
    continued-fraction map on reduced quadratic irrationals of discriminant D.
    For survivors with D > EXACT_LIMIT whose discriminant has t >= 5 prime
    divisors the script records only h >= 2^(t-2) >= 8 (genus theory).

Step 3 (independent check).  For every survivor the regulator R is read off
    the principal cycle and h is recomputed in floating point from the class
    number formula  h R = sqrt(D) L(1, chi_D) / 2,  with L(1, chi_D) from its
    rapidly convergent theta-series.  The two values must agree.

Requires numpy and scipy.  Runtime: a few minutes for BOUND = 10^10, H = 4.
Usage:  erd_census.py [BOUND] [H] [OUTPUT.json] [EXACT_LIMIT] [PMAX]
"""
import sys, json, math, time
from math import isqrt, log, sqrt, pi
import numpy as np
from scipy.special import erfc, exp1

BOUND = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 10
H = int(sys.argv[2]) if len(sys.argv) > 2 else 4
OUT = sys.argv[3] if len(sys.argv) > 3 else "erd_census.json"
EXACT_LIMIT = int(float(sys.argv[4])) if len(sys.argv) > 4 else 3 * 10 ** 7
t0 = time.time()


# ----------------------------------------------------------------- utilities
def primes_upto(m):
    s = np.ones(m + 1, dtype=bool); s[:2] = False
    for i in range(2, isqrt(m) + 1):
        if s[i]:
            s[i * i::i] = False
    return [int(x) for x in np.nonzero(s)[0]]


def kronecker(D, n):
    """Kronecker symbol (D/n) for a discriminant D > 0 and n >= 1"""
    if n == 1:
        return 1
    res = 1
    e = (n & -n).bit_length() - 1
    if e:
        if D % 2 == 0:
            return 0
        if e % 2 and D % 8 in (3, 5):
            res = -res
        n >>= e
    a = D % n                      # Jacobi symbol (D/n), n odd positive
    while a:
        f = (a & -a).bit_length() - 1
        a >>= f
        if f % 2 and n % 8 in (3, 5):
            res = -res
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a, n = n % a, a
    return res if n == 1 else 0


def squarefree(d, plist):
    for p in plist:
        if p * p > d:
            break
        if d % (p * p) == 0:
            return False
    return True


def omega(N, plist):
    """number of distinct prime divisors"""
    k = 0
    for p in plist:
        if p * p > N:
            break
        if N % p == 0:
            k += 1
            while N % p == 0:
                N //= p
    return k + (1 if N > 1 else 0)


def divisors(N, plist):
    ds = [1]
    for p in plist:
        if p * p > N:
            break
        if N % p == 0:
            e = 0
            while N % p == 0:
                N //= p; e += 1
            ds = [x * p ** k for x in ds for k in range(e + 1)]
    if N > 1:
        ds = [x * q for x in ds for q in (1, N)]
    return ds


def class_number_exact(D, plist):
    """(h, R, number of reduced irrationals): h = number of cycles of the
    continued-fraction map on reduced (b + sqrt D)/(2a), a > 0."""
    s = isqrt(D)
    red = set()
    for b in range(s, 0, -1):
        if (b - D) % 2:
            continue
        N = (D - b * b) // 4
        for a in divisors(N, plist):
            if 2 * a + b >= s + 1 and 2 * a - b <= s:
                red.add((a, b))
    seen, cycles, R = set(), 0, None
    rD = sqrt(D)
    b0 = s if (s - D) % 2 == 0 else s - 1
    order = [(1, b0)] + sorted(red)
    for start in order:
        if start in seen:
            continue
        assert start in red
        cycles += 1
        a, b = start
        acc = 0.0
        while (a, b) not in seen:
            seen.add((a, b))
            acc += log((b + rD) / (2 * a))
            q = (b + s) // (2 * a)
            b = 2 * a * q - b
            a = (D - b * b) // (4 * a)
        if start == (1, b0):
            R = acc
    assert seen == red
    return cycles, R, len(red)


def L1(D):
    """L(1, chi_D) for a fundamental discriminant D > 0 (theta series)."""
    M = int(7 * sqrt(D)) + 10
    n = np.arange(1, M + 1, dtype=np.float64)
    chi = np.array([kronecker(D, k) for k in range(1, M + 1)], dtype=np.float64)
    return float(np.sum(chi * (erfc(n * sqrt(pi / D)) / n + exp1(pi * n * n / D) / sqrt(D))))


# --------------------------------------------------------------- enumeration
Nmax = isqrt(BOUND + 4) + 3            # d >= n^2 - 4n, so n <= 2 + sqrt(d + 4)
ns, rs = [], []
for r in range(1, 4 * Nmax + 1):
    step = r // math.gcd(r, 4)         # n must be a multiple of r / gcd(r, 4)
    arr = np.arange(step, Nmax + 1, step, dtype=np.int64)
    ns.append(arr); rs.append(np.full(arr.shape, r, dtype=np.int64))
n = np.concatenate(ns); rabs = np.concatenate(rs)
n = np.concatenate([n, n]); r = np.concatenate([rabs, -rabs]); rabs = np.abs(r)
d = n * n + r
keep = (d >= 2) & (d % 4 != 0)
n, r, rabs, d = n[keep], r[keep], rabs[keep], d[keep]
D = np.where(d % 4 == 1, d, 4 * d)
keep = D < BOUND
n, r, rabs, d, D = n[keep], r[keep], rabs[keep], d[keep], D[keep]
T = 4 * n * n // rabs + 2 + 2 * np.sign(r)
assert np.all((4 * n * n) % rabs == 0)
total_pairs = int(n.size)
print(f"BOUND = {BOUND:.3e}, H = {H}")
print(f"pairs (n, r) with r | 4n, d = n^2 + r >= 2, 4 not dividing d, D < BOUND: {total_pairs}")
print(f"largest n: {int(n.max())};  largest D: {int(D.max())}")

# -------------------------------------------------------------------- filter
def has_generator(Dv, yv, m, p):
    """Is there x with x^2 - D y^2 = +-4m and (x + y sqrt D)/2 not divisible by p?
    Dv, yv: int64 arrays (or scalars) broadcast together; m = p^j.
    D y^2 may exceed 2^63.  x is located in floating point (error far below 1)
    and the equation is then verified in wrap-around int64 arithmetic; since
    |x^2 - D y^2 -+ 4m| < 2^63 for the candidates, equality modulo 2^64 is
    equality."""
    Dv = np.asarray(Dv, dtype=np.int64); yv = np.asarray(yv, dtype=np.int64)
    Df = Dv.astype(np.float64); yf = yv.astype(np.float64)
    hit = np.zeros(np.broadcast(Dv, yv).shape, dtype=bool)
    with np.errstate(over="ignore"):
        dy2 = Dv * yv * yv
        for sgn in (1, -1):
            vf = Df * yf * yf + sgn * 4.0 * m
            x0 = np.rint(np.sqrt(np.maximum(vf, 0.0))).astype(np.int64)
            for dx in (-1, 0, 1):
                x = x0 + dx
                ok = (x >= 0) & (vf > -0.5) & (x * x - dy2 - sgn * 4 * m == 0)
                if p == 2:
                    ok &= ~((yv % 2 == 0) & ((x - yv) % 4 == 0))
                hit |= ok
    return hit


plist = primes_upto(120000)
PMAX = int(sys.argv[5]) if len(sys.argv) > 5 else 113
filter_primes = [p for p in plist if p <= PMAX]
alive = np.ones(total_pairs, dtype=bool)
Tf = T.astype(np.float64); Dfl = D.astype(np.float64)
print("\nStep 1: split-prime filter")
print(f"  {'p':>4} {'alive before':>13} {'split':>10} {'discarded':>10} {'alive after':>12} {'max y':>10}")
for p in filter_primes:
    idx = np.nonzero(alive)[0]
    if idx.size == 0:
        break
    Dp = D[idx]
    if p == 2:
        split = (Dp % 8 == 1)
    else:
        qr = np.zeros(p, dtype=bool)
        qr[[(x * x) % p for x in range(1, p)]] = True
        split = qr[Dp % p]
    idx = idx[split]
    Dp = D[idx]
    solved = np.zeros(idx.size, dtype=bool)        # some j <= H has a generator
    maxy = 0
    for j in range(1, H + 1):
        m = p ** j
        # y <= sqrt(m T / D); one extra unit absorbs rounding (a longer range is harmless)
        Y = np.floor(np.sqrt(m * Tf[idx] / Dfl[idx])).astype(np.int64) + 1
        ymax = int(Y.max()) if Y.size else 0
        maxy = max(maxy, ymax)
        todo = np.nonzero(~solved)[0]
        if todo.size * 40 > ymax:                  # many fields, short range: loop over y
            for y in range(1, ymax + 1):
                if p > 2 and y % p == 0:
                    continue    # (x + y sqrt D)/2 divisible by p: not a generator of P^j
                sel = np.nonzero((Y >= y) & ~solved)[0]
                if sel.size == 0:
                    continue
                solved[sel[has_generator(Dp[sel], np.int64(y), m, p)]] = True
        else:                                      # few fields, long range: loop over fields
            for k in todo:
                yk = int(Y[k])
                for a in range(1, yk + 1, 4_000_000):
                    ys = np.arange(a, min(yk, a + 3_999_999) + 1, dtype=np.int64)
                    if p > 2:
                        ys = ys[ys % p != 0]
                    if has_generator(Dp[k], ys, m, p).any():
                        solved[k] = True
                        break
    killed = idx[~solved]
    before = int(alive.sum())
    alive[killed] = False
    print(f"  {p:>4} {before:>13} {idx.size:>10} {killed.size:>10} {int(alive.sum()):>12} {maxy:>10}", flush=True)

surv = np.nonzero(alive)[0]
print(f"\npairs not discarded by the filter: {surv.size}   ({time.time() - t0:.0f} s)")

# ----------------------------------------------------------------- survivors
by_d = {}
for i in surv:
    by_d.setdefault(int(d[i]), []).append((int(n[i]), int(r[i])))
sqf = {dd: reps for dd, reps in by_d.items() if squarefree(dd, plist)}
print(f"distinct d among them: {len(by_d)};  squarefree: {len(sqf)}")
print(f"largest squarefree surviving d: {max(sqf)}")

print("\nStep 2: the squarefree survivors")
print(f"  D <= {EXACT_LIMIT:.1e}: exact class number by cycle count")
print(f"  D >  {EXACT_LIMIT:.1e}: h >= 2^(t-2) >= 8 by genus theory when D has t >= 5 prime divisors;")
print("                 exact class number otherwise")
records, genus_only = [], []
for dd in sorted(sqf):
    DD = dd if dd % 4 == 1 else 4 * dd
    t = omega(DD, plist)
    if DD > EXACT_LIMIT and t >= 5:
        genus_only.append(dict(d=dd, D=DD, t=t, reps=sqf[dd]))
        continue
    h, R, nred = class_number_exact(DD, plist)
    assert h % 2 ** max(t - 2, 0) == 0           # genus theory: 2^(t-2) divides h
    records.append(dict(d=dd, D=DD, h=h, R=R, reduced=nred, reps=sqf[dd], t=t))
print(f"  exact: {len(records)} fields (largest D = {max(r_['D'] for r_ in records)});"
      f"  genus bound only: {len(genus_only)} fields"
      + (f" (D from {min(g['D'] for g in genus_only)} to {max(g['D'] for g in genus_only)})" if genus_only else ""))
hist = {}
for rec in records:
    hist[rec["h"]] = hist.get(rec["h"], 0) + 1
print("  class number : number of surviving squarefree d")
for h in sorted(hist):
    print(f"  {h:>12} : {hist[h]}")

print("\nStep 3: independent check by the analytic class number formula")
worst = 0.0
for rec in records:
    ha = sqrt(rec["D"]) * L1(rec["D"]) / (2 * rec["R"])
    rec["h_analytic"] = ha
    worst = max(worst, abs(ha - rec["h"]))
    n0, r0 = rec["reps"][0]
    eps0 = (n0 + sqrt(rec["d"])) ** 2 / abs(r0)
    assert rec["R"] <= log(eps0) + 1e-9          # R <= log(eta)
    assert log(eps0) <= 2 * log(2 * sqrt(rec["d"]) + 3) + 1e-12
    k = log(eps0) / rec["R"]
    assert abs(k - round(k)) < 1e-6              # eta is a power of the fundamental unit
print(f"  max |h_analytic - h_exact| over {len(records)} fields: {worst:.2e}")
assert worst < 1e-6

# known class numbers h(d), squarefree d < 100, as a test of class_number_exact
two = {10, 15, 26, 30, 34, 35, 39, 42, 51, 55, 58, 65, 66, 70, 74, 78, 85, 87, 91, 95}
for dd in range(2, 100):
    if squarefree(dd, plist):
        DD = dd if dd % 4 == 1 else 4 * dd
        want = 3 if dd == 79 else 4 if dd == 82 else 2 if dd in two else 1
        assert class_number_exact(DD, plist)[0] == want, dd
print("  class_number_exact reproduces the classical table for all squarefree d < 100")

# -------------------------------------------------------------------- output
print(f"\nERD-type fields with class number h <= {H} (D < BOUND)")
final = {}
for h in range(1, H + 1):
    ds = [rec["d"] for rec in records if rec["h"] == h]
    final[h] = ds
    print(f"\nh = {h}: {len(ds)} fields, largest d = {max(ds) if ds else '-'}")
    line = "  "
    for x in ds:
        if len(line) + len(str(x)) + 2 > 96:
            print(line); line = "  "
        line += f"{x}, "
    print(line.rstrip(", "))
json.dump(dict(bound=BOUND, H=H, pairs=total_pairs, survivors=int(surv.size),
               filter_primes=filter_primes, fields=final, genus_only=genus_only,
               records=[dict(d=r_["d"], D=r_["D"], h=r_["h"], regulator=r_["R"],
                             reduced=r_["reduced"], representations=r_["reps"], t=r_["t"],
                             h_analytic=r_["h_analytic"]) for r_ in records]),
          open(OUT, "w"), indent=1)
print(f"\nwrote {OUT};  total time {time.time() - t0:.0f} s")
