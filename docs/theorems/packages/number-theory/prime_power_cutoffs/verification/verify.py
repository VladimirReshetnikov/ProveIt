#!/usr/bin/env python3
"""
verify.py -- independent checks for "A prime plus a multiple of a prime k-th power".

Standard library only.  Everything is exact integer arithmetic, except logarithms, which
are taken with 80-digit decimal arithmetic and rounded outward.

Sections
  A  fifth powers: the stored list of exceptions (no representation; grouping; nesting
     with the published lists for k = 2, 3, 4; a second enumeration for q >= 17)
  B  fifth powers: multiples of B_q up to the conditional least-prime bound, q = 43..59
  C  fifth powers: B_q > 25 q^10 log^2 q for all primes q >= 61
  D  growth: thresholds Q_k, conditional upper bounds U(k), tail inequality
  E  growth: the unconditional exceptions of Theorem 1.2 and the window count
  F  explicit exceptions for k = 6..10 found by search

Usage:  python3 verify.py            (about two minutes)
"""
import math
import os
import sys
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR

getcontext().prec = 80
HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok)))
    print(("PASS  " if ok else "FAIL  ") + name + (("   [" + detail + "]") if detail else ""))
    sys.stdout.flush()


# ----------------------------------------------------------------------------- arithmetic
def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(range(i * i, n + 1, i)))
    return s


SMALL = sieve(2000)
PRIMES = [i for i in range(2001) if SMALL[i]]
MR_BASES = PRIMES[:13]  # deterministic below 3.3 * 10^24 (Sorenson--Webster)
MR_LIMIT = 3317044064679887385961981


def is_prime_mr(n):
    if n < 2:
        return False
    for p in PRIMES[:46]:
        if n == p:
            return True
        if n % p == 0:
            return False
    if n < 199 * 199:
        return True
    assert n < MR_LIMIT
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


BIG = None  # sieve used for the list checks


def is_prime(n):
    if BIG is not None and n < len(BIG):
        return bool(BIG[n])
    return is_prime_mr(n)


def representation(n, k, prime_test=is_prime):
    """(p, r) with n = p + m r^k, m >= 1, or None."""
    for r in PRIMES:
        rk = r**k
        if rk > n - 2:
            return None
        if n % r == 0:
            if (n - r) % rk == 0:
                return (r, r)
            continue
        p = n - rk
        while p >= 2:
            if prime_test(p):
                return (p, r)
            p -= rk
    raise RuntimeError("prime table too short")


def least_nondividing_prime(n):
    for r in PRIMES:
        if n % r:
            return r


def primorial_below(q):
    b = 1
    for r in PRIMES:
        if r >= q:
            return b
        b *= r


def log_bounds(x):
    """(lower, upper) decimal bounds for log x."""
    v = Decimal(x).ln()
    e = Decimal(10) ** (-70)
    return v * (1 - e), v * (1 + e)


def f_bounds(k, q):
    """integers lo <= (phi(q^k) k log q)^2 <= hi"""
    phi = q ** (k - 1) * (q - 1)
    lo, hi = log_bounds(q)
    a = (Decimal(phi * k) * lo) ** 2
    b = (Decimal(phi * k) * hi) ** 2
    return int(a.to_integral_value(rounding=ROUND_FLOOR)), int(b.to_integral_value(rounding=ROUND_CEILING))


# ------------------------------------------------------------------------------ section A
def section_A():
    global BIG
    print("\n== A. fifth powers: the list of exceptions")
    rows = [tuple(map(int, l.split())) for l in open(os.path.join(HERE, "exceptions_k5.txt"))]
    exc = [n for _, n in rows]
    check("A1 list has 10457 entries, strictly increasing, largest 135795660",
          len(exc) == 10457 and all(a < b for a, b in zip(exc, exc[1:])) and exc[-1] == 135795660)
    check("A2 largest exception equals 14 * 19#", 135795660 == 14 * primorial_below(23))
    check("A3 stored least nondividing primes are right", all(least_nondividing_prime(n) == q for q, n in rows))
    groups = {}
    for q, _ in rows:
        groups[q] = groups.get(q, 0) + 1
    expected = {2: 25, 3: 211, 5: 1798, 7: 2964, 11: 4121, 13: 1002, 17: 297, 19: 35, 23: 4}
    check("A4 group sizes by least nondividing prime", groups == expected, str(sorted(groups.items())))
    BIG = sieve(exc[-1] + 10)
    check("A5 no listed integer is a prime plus a multiple of a prime fifth power (sieve lookup)",
          all(representation(n, 5) is None for n in exc))
    # neighbours are representable: an inexpensive sanity test of the test itself
    check("A6 n+1 is representable for every listed n > 200 (a test of the test)",
          all(representation(n + 1, 5) is not None for n in exc if n > 200))
    x4 = [n for n in exc if representation(n, 4) is None]
    x3 = [n for n in x4 if representation(n, 3) is None]
    x2 = [n for n in x3 if representation(n, 2) is None]
    check("A7 restriction to fourth powers: 811 exceptions, largest 1561560", len(x4) == 811 and x4[-1] == 1561560)
    check("A8 restriction to cubes: 62 exceptions, largest 10500", len(x3) == 62 and x3[-1] == 10500)
    check("A9 restriction to squares: 1,2,3,4,5,8,24", x2 == [1, 2, 3, 4, 5, 8, 24])
    # second enumeration for q >= 17 from the exact maxima M_q
    M = {17: 315336761, 19: 560465671, 23: 1534004347, 29: 5895392441, 31: 8415330947}
    ok, counts = True, []
    for q, m in M.items():
        b = primorial_below(q)
        found = [n for n in range(b, m + 1, b) if n % q and representation(n, 5) is None]
        counts.append((q, len(range(b, m + 1, b)) - len([n for n in range(b, m + 1, b) if n % q == 0]), len(found)))
        ok &= found == [n for qq, n in rows if qq == q]
    check("A10 second enumeration of the candidates B_q t <= M_q for q = 17..31", ok, str(counts))
    for q, m in M.items():
        # M_q is a prime and no smaller prime lies in its class: M_q is a lower bound for the maximum
        qk = q**5
        check("A11 M_%d = %d is the least prime in its class modulo %d^5" % (q, m, q),
              is_prime(m) and all(not is_prime(p) for p in range(m - qk, 1, -qk)))
    check("A12 B_29 = 223092870, B_31 = 6469693230",
          primorial_below(29) == 223092870 and primorial_below(31) == 6469693230)
    check("A14 counts up to 10^2, ..., 10^8 are 72, 337, 1373, 4180, 7460, 10226, 10456",
          [sum(1 for n in exc if n <= 10**j) for j in range(2, 9)] == [72, 337, 1373, 4180, 7460, 10226, 10456])
    # certificate for the largest exception
    n = exc[-1]
    print("   certificate for n = %d (least prime factor of each n - j r^5):" % n)
    okc = True
    for r in PRIMES:
        rk = r**5
        if rk > n - 2:
            break
        if n % r == 0:
            okc &= (n - r) % rk != 0
            continue
        wit = []
        p = n - rk
        while p >= 2:
            lp = next((s for s in range(2, math.isqrt(p) + 1) if p % s == 0), None)
            okc &= lp is not None
            wit.append(lp)
            p -= rk
        print("     r=%d: %s" % (r, " ".join(map(str, wit))))
    check("A13 certificate for the largest exception", okc)
    return exc


# ------------------------------------------------------------------------------ section B
def section_B():
    print("\n== B. fifth powers: multiples of B_q below the conditional bound")
    expected = {43: 23409, 47: 1397, 53: 105, 59: 6}
    for q in (59, 53, 47, 43):
        b, qk = primorial_below(q), q**5
        hi = f_bounds(5, q)[1]
        count, fail = 0, 0
        for n in range(b, hi + 1, b):
            if n % q == 0:
                continue
            count += 1
            p = n - qk
            while p >= 2 and not is_prime_mr(p):
                p -= qk
            fail += p < 2
        check("B q=%d: all %d multiples of B_q up to %d have a smaller prime in their class" % (q, count, hi),
              fail == 0 and count == expected[q])
    # exact maxima for 37 <= q <= 47 (sieve of census.c): unconditional exclusion of these q
    M = {37: 22799254441, 41: 38517849079, 43: 56204596381, 47: 84549881357}
    check("B' M_q < B_q for q = 37, 41, 43, 47", all(m < primorial_below(q) for q, m in M.items()))
    for q, m in M.items():
        qk = q**5
        check("B' M_%d = %d is the least prime in its class modulo %d^5" % (q, m, q),
              is_prime_mr(m) and all(not is_prime_mr(p) for p in range(m - qk, 1, -qk)))
    # unconditional range: multiples of B_53 and B_59 below B_61 = 59#
    top = primorial_below(61)
    check("B'' f_5(53) < 6.64e19, f_5(59) < 2.06e20, 59# = 1922760350154212639070 > 1.92e21",
          f_bounds(5, 53)[1] < 664 * 10**17 and f_bounds(5, 59)[1] < 206 * 10**18
          and top == 1922760350154212639070 and top > 192 * 10**19)
    for q in (53, 59):
        b, qk = primorial_below(q), q**5
        count, fail = 0, 0
        for n in range(b, top, b):
            if n % q == 0:
                continue
            count += 1
            p = n - qk
            while p >= 2 and not is_prime_mr(p):
                p -= qk
            fail += p < 2
        check("B'' q=%d: all %d multiples of B_q below 59# = %d have a smaller prime in their class" % (q, count, top),
              fail == 0)


# ------------------------------------------------------------------------------ section C
def section_C():
    print("\n== C. fifth powers: B_q > 25 q^10 log^2 q for q >= 61")
    big = sieve(1400)
    ok, b = True, primorial_below(61)
    last = None
    for q in range(61, 1400):
        if not big[q]:
            continue
        g_hi = int((Decimal(25 * q**10) * log_bounds(q)[1] ** 2).to_integral_value(rounding=ROUND_CEILING))
        ok &= b > g_hi
        last = q
        b *= q
    check("C1 exact comparison for all primes 61 <= q <= %d" % last, ok and last >= 1301)
    check("C2 f_5(q) <= 25 q^10 log^2 q and B_59 <= f_5(59)", primorial_below(59) <= f_bounds(5, 59)[0])
    # induction step: 1024 (log 2q / log q)^2 <= q for q >= 1301 (left side decreases in q)
    lhs = Decimal(1024) * (log_bounds(2 * 1301)[1] / log_bounds(1301)[0]) ** 2
    check("C3 induction constant 1024 (log 2q/log q)^2 <= q at q = 1301", lhs < 1301, "%.2f" % lhs)


# ------------------------------------------------------------------------------ section D
def h(k, x):
    return x * (1 - 1 / math.log(x)) - (2 * k + 1) * math.log(x) - 2 * math.log(math.log(x)) - 2 * math.log(k)


def thresholds(k, pr):
    """Q_k = largest prime q with B_q <= f_k(q); verifies B_q > f_k(q) for all larger primes."""
    x0 = max(43, 4 * k + 4)
    while h(k, x0) < 0.5:
        x0 += 1
    b, Q, clean = 1, None, True
    for q in pr:
        if q > x0 + 50:
            break
        lo, hi = f_bounds(k, q)
        if b <= lo:
            Q = q
        elif b > hi:
            pass
        else:
            clean = False
        b *= q
    return Q, x0, clean


def section_D():
    print("\n== D. growth: conditional upper bounds")
    pr = [i for i, v in enumerate(sieve(5000)) if v]
    table = []
    ok = True
    for k in range(2, 13):
        Q, x0, clean = thresholds(k, pr)
        ok &= clean and Q is not None and Q < x0
        table.append((k, Q, x0, f_bounds(k, Q)[1]))
    check("D1 thresholds Q_k determined without ambiguity, k = 2..12", ok)
    check("D2 Q_k = 23, 37, 43, 59, 71, 79, 97, 103, 109, 131, 149 for k = 2..12",
          [t[1] for t in table] == [23, 37, 43, 59, 71, 79, 97, 103, 109, 131, 149])
    # Rosser--Schoenfeld (3.16), theta(x) > x (1 - 1/log x) for x >= 41: numerical confirmation to 2*10^6
    big = sieve(2_000_000)
    theta, okrs, worst = 0.0, True, 1e9
    for x in range(2, 2_000_001):
        if big[x]:
            theta += math.log(x)
        if x >= 41:
            d = theta - x * (1 - 1 / math.log(x))
            worst = min(worst, d)
            okrs &= d > 0
    check("D3 theta(x) > x(1 - 1/log x) confirmed for 41 <= x <= 2*10^6", okrs, "min difference %.3f" % worst)
    # h_k increasing beyond 4k+4: derivative lower bound 3/4 - (2k+1)/x - 2/(x log x) > 0
    check("D4 derivative bound 3/4 - (2k+1)/x - 2/(x log x) > 0 at x = 4k+4, k = 2..200",
          all(0.75 - (2 * k + 1) / (4 * k + 4) - 2 / ((4 * k + 4) * math.log(4 * k + 4)) > 0 for k in range(2, 201)))
    return table


# ------------------------------------------------------------------------------ section E
def theorem_A_exception(k, pr):
    """largest n = t y# <= (y+)^k + 1 with r^k not dividing n - r for all r <= y, maximised over y"""
    best = (0, None, None)
    prim = 1
    for i, y in enumerate(pr[:-1]):
        prim *= y
        yp = pr[i + 1]
        N = yp**k + 1
        T = N // prim
        if T == 0:
            break
        t = T
        while t >= 1 and any((t * prim - r) % r**k == 0 for r in pr[: i + 1]):
            t -= 1
        if t >= 1:
            window_ok = (T - t) < 2 * (i + 1)
            if t * prim > best[0]:
                best = (t * prim, y, window_ok if (k >= 3 and T >= 2 * (i + 1)) else True)
    return best


def section_E():
    print("\n== E. growth: unconditional exceptions")
    pr = [i for i, v in enumerate(sieve(400)) if v]
    s, N = 0.0, 1_000_000
    for p, v in enumerate(sieve(N)):
        if v:
            s += 1.0 / (p * p)
    check("E1 sum over primes of p^-2 < 1/2", s + 1.0 / (N - 1) < 0.5, "%.6f" % s)
    table, ok, okw = [], True, True
    for k in range(2, 13):
        n, y, w = theorem_A_exception(k, pr)
        okw &= w
        # direct check: every prime r with r^k <= n - 2 divides n and r^k does not divide n - r
        direct = all((n % r == 0 and (n - r) % r**k != 0) for r in pr if r**k <= n - 2)
        ok &= direct and (k > 6 or representation(n, k, is_prime_mr) is None)
        table.append((k, y, n))
    check("E2 the integers of Theorem 1.2 are exceptions, k = 2..12", ok, str([(k, n) for k, _, n in table[:5]]))
    check("E3 the good multiplier lies within 2 pi(y) of the top (k >= 3)", okw)
    return table


# ------------------------------------------------------------------------------ section F
def section_F():
    print("\n== F. explicit exceptions for k = 6..10")
    path = os.path.join(HERE, "lower_bounds.txt")
    rows = [tuple(map(int, l.split())) for l in open(path) if l.strip() and not l.startswith("#")]
    for k, q, n in rows:
        b = primorial_below(q)
        ok = n % b == 0 and n % q != 0 and representation(n, k, is_prime_mr) is None
        check("F k=%d: n = %d = %d * B_%d has no representation" % (k, n, n // b, q), ok)
    return rows


if __name__ == "__main__":
    section_A()
    section_B()
    section_C()
    tD = section_D()
    tE = section_E()
    tF = section_F()
    print("\n== growth table")
    print("  k   Q_k   tail from   conditional upper bound U(k)        unconditional exception (Thm 1.2)")
    for (k, Q, x0, U), (_, y, n) in zip(tD, tE):
        print("%3d %5d %8d   %-36d %d  (y=%d)" % (k, Q, x0, U, n, y))
    with open(os.path.join(HERE, "growth_table.csv"), "w") as fh:
        fh.write("k,Q_k,log10_U,U,theorem_1_2_exception,y\n")
        for (k, Q, x0, U), (_, y, n) in zip(tD, tE):
            fh.write("%d,%d,%.3f,%d,%d,%d\n" % (k, Q, math.log10(U), U, n, y))
    bad = [n for n, ok in RESULTS if not ok]
    print("\n%d checks, %d failed" % (len(RESULTS), len(bad)))
    sys.exit(1 if bad else 0)
