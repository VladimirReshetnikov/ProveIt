#!/usr/bin/env python3
"""Checks for Section 5 (rectangular exponents, min-plus convolution, knapsack).

  (a) Proposition 5.1: with the catalogued rectangular exponent
          omega(x,y,z) = x + y + max(0,(x+y)z-xy)^2 / (4xyz),  x >= y >= z > 0,
      the equation omega(1,mu,1) = 1 + 2 mu - t has the unique solution
          mu(t) = (t + sqrt(1+t^2))/2,   0 <= t <= 3/4,
      and mu(0) = 1/2 (the exponent mu of AF-F18).  Checked in exact
      arithmetic at rational points where sqrt(1+t^2) is rational, and by
      bisection on a grid.
  (b) Lemma 5.4: the reduction of (min,+)-convolution of length n to
      ceil(sqrt n) (min,+)-products of square matrices of side about sqrt n,
      tested against the quadratic definition, with the sentinel of the paper.
  (c) Lemma 5.6: unbounded knapsack by repeated (max,+)-squaring, tested
      against the textbook dynamic programme.
  (d) the exponent bookkeeping of Theorem 5.5 / Corollary 5.7, in exact
      rational arithmetic.

Pure Python, no dependencies.
"""
import random
from fractions import Fraction as Fr
from math import isqrt, sqrt


# ------------------------------------------------------------ (a) exponents
def omega(a, b, c):
    x, y, z = sorted((Fr(a), Fr(b), Fr(c)), reverse=True)
    e = max(Fr(0), (x + y) * z - x * y)
    return x + y + e * e / (4 * x * y * z)


def check_exponents():
    assert omega(1, 1, 1) == Fr(9, 4)
    assert omega(1, Fr(1, 2), 1) == 2 and omega(1, Fr(1, 2) + Fr(1, 1000), 1) > 2
    # exact check at t = (u^2-1)/(2u), where sqrt(1+t^2) = (u^2+1)/(2u), mu = u/2
    for u in [Fr(1), Fr(21, 20), Fr(11, 10), Fr(6, 5), Fr(5, 4), Fr(3, 2), Fr(2)]:
        t = (u * u - 1) / (2 * u)
        mu = u / 2
        assert 0 <= t <= Fr(3, 4) and Fr(1, 2) <= mu <= 1
        assert omega(1, mu, 1) == 1 + 2 * mu - t, (u, t, mu)
    # uniqueness / closed form on a grid: g(mu) = omega(1,mu,1) - 1 - 2mu + t is
    # strictly decreasing on (0,1]
    for k in range(0, 76):
        t = Fr(k, 100)
        g = lambda m: omega(1, m, 1) - 1 - 2 * m + t
        lo, hi = Fr(1, 1000), Fr(1)
        assert g(lo) > 0 >= g(hi)
        prev = None
        for i in range(1, 200):
            val = g(Fr(i, 200))
            assert prev is None or val < prev
            prev = val
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if g(mid) > 0 else (lo, mid)
        assert abs(float(lo) - (float(t) + sqrt(1 + float(t) ** 2)) / 2) < 1e-12
    print('(a) omega(1,1,1) = 9/4, alpha = 1/2, mu(t) = (t + sqrt(1+t^2))/2 on [0, 3/4]: OK')
    # a few closed-form values used in Remark 5.3
    table = {k: omega(k // 3, (k + 1) // 3, (k + 2) // 3) for k in range(3, 10)}
    print('    clique exponents omega(floor(k/3), ceil((k-1)/3), ceil(k/3)), k = 3..9:',
          ', '.join(f'{k}: {v}' for k, v in table.items()))


# ---------------------------------------------- (b) convolution via products
def minplus_product(A, B, calls):
    calls[0] += 1
    n, m, p = len(A), len(B), len(B[0])
    return [[min(A[i][k] + B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def minconv_naive(a, b):
    n = len(a)
    return [min(a[i] + b[k - i] for i in range(max(0, k - n + 1), min(k, n - 1) + 1))
            for k in range(2 * n - 1)]


def minconv_by_products(a, b):
    """Lemma 5.4.  Returns the convolution and the number / side of the products."""
    n = len(a)
    s = isqrt(n - 1) + 1                       # s = ceil(sqrt n)
    U = max(max(map(abs, a)), max(map(abs, b)))
    INF = 4 * U + 1                            # sentinel: |entries| <= 4U+1
    side = s + 1
    A = [[a[s * x + y] if s * x + y < n else INF for y in range(s)] for x in range(side)]
    c = [None] * (2 * n - 1)
    calls = [0]
    for r in range(s):
        Bm = [[b[s * z + r - y] if 0 <= s * z + r - y < n else INF for z in range(side)]
              for y in range(s)]
        C = minplus_product(A, Bm, calls)
        for x in range(side):
            for z in range(side):
                k = s * (x + z) + r
                if k < 2 * n - 1 and C[x][z] <= 2 * U:      # genuine pair (i, j)
                    if c[k] is None or C[x][z] < c[k]:
                        c[k] = C[x][z]
    return c, calls[0], side


def check_convolution(rng):
    for trial in range(300):
        n = rng.randint(1, 60)
        U = rng.choice([1, 10, 10 ** 6])
        a = [rng.randint(-U, U) for _ in range(n)]
        b = [rng.randint(-U, U) for _ in range(n)]
        c, calls, side = minconv_by_products(a, b)
        assert c == minconv_naive(a, b), (a, b)
        assert calls == isqrt(n - 1) + 1 and side == isqrt(n - 1) + 2
    print('(b) (min,+)-convolution = ceil(sqrt n) products of side ceil(sqrt n)+1: OK (300 instances)')


# -------------------------------------------------- (c) unbounded knapsack
NEGINF = None


def maxconv_trunc(f, g, t):
    out = [NEGINF] * (t + 1)
    for i, fi in enumerate(f):
        if fi is NEGINF:
            continue
        for j in range(0, t + 1 - i):
            if g[j] is NEGINF:
                continue
            if out[i + j] is NEGINF or fi + g[j] > out[i + j]:
                out[i + j] = fi + g[j]
    return out


def knapsack_by_squaring(items, t):
    f = [NEGINF] * (t + 1)
    f[0] = 0
    for w, v in items:
        if w <= t and (f[w] is NEGINF or v > f[w]):
            f[w] = v
    rounds = 0
    while (1 << rounds) < max(t, 1):
        f = maxconv_trunc(f, f, t)
        rounds += 1
    return max(e for e in f if e is not NEGINF), rounds


def knapsack_dp(items, t):
    dp = [0] * (t + 1)
    for c in range(1, t + 1):
        dp[c] = dp[c - 1]
        for w, v in items:
            if w <= c:
                dp[c] = max(dp[c], dp[c - w] + v)
    return dp[t]


def check_knapsack(rng):
    for trial in range(300):
        t = rng.randint(1, 70)
        items = [(rng.randint(1, 25), rng.randint(0, 40)) for _ in range(rng.randint(1, 8))]
        got, rounds = knapsack_by_squaring(items, t)
        assert got == knapsack_dp(items, t), (items, t)
        assert rounds == (t - 1).bit_length()
    print('(c) unbounded knapsack by ceil(log2 t) truncated (max,+)-squarings: OK (300 instances)')


# ------------------------------------------------------ (d) the exponents
def check_bookkeeping():
    s_tri = Fr(175, 100000)                 # Exact Triangle: n^(3 - 0.00175)       [AF-F09]
    e_prod = 3 - s_tri / 3                  # (min,+)-product: n^(3 - 0.00175/3)    [AF-F11]
    assert e_prod == Fr(35993, 12000) and e_prod < Fr(299942, 100000)
    e_conv = Fr(1, 2) + e_prod / 2          # sqrt(n) products of side sqrt(n)
    assert e_conv == 2 - s_tri / 6 == Fr(47993, 24000)
    assert Fr(199970, 100000) < e_conv < Fr(199971, 100000)
    e_3sum = 2 - s_tri / 2                  # 3SUM: n^(2 - 0.00175/2)               [AF-F11]
    assert e_3sum < Fr(19992, 10000)
    assert 3 - Fr(9, 4) == Fr(3, 4)          # Zwick's range t < 3 - omega
    print(f'(d) (min,+)-product exponent {e_prod} = {float(e_prod):.6f}; '
          f'convolution exponent {e_conv} = {float(e_conv):.6f} < 1.99971: OK')


if __name__ == '__main__':
    rng = random.Random(94)
    check_exponents()
    check_convolution(rng)
    check_knapsack(rng)
    check_bookkeeping()
    print('OK')
