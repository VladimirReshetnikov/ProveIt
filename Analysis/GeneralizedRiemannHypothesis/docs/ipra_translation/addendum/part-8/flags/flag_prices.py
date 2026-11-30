"""Exact lower bounds for exterior heights on one rational flag.

All matrices use row-major order. G is a positive rational Gram matrix.
The local maps Z_p^v -> Q_p^h have full column rank. At unlisted primes
the basis has the ordinary integral gauge. Local valuations take v_p(p)=1.
The cost calculator uses elimination on prefixes, without exterior matrices.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm, prod


def rational(rows):
    a = [list(map(F, row)) for row in rows]
    if not a or not a[0] or any(len(row) != len(a[0]) for row in a):
        raise ValueError("a nonempty rectangular matrix is required")
    return a


def identity(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(col) for col in zip(*a)]


def multiply(a, b):
    if len(a[0]) != len(b):
        raise ValueError("incompatible matrix sizes")
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def det(rows):
    if not rows:
        return F(1)
    a = rational(rows)
    n = len(a)
    if len(a[0]) != n:
        raise ValueError("determinant requires a square matrix")
    ans = F(1)
    for k in range(n):
        j = next((i for i in range(k, n) if a[i][k]), None)
        if j is None:
            return F(0)
        if j != k:
            a[k], a[j] = a[j], a[k]
            ans = -ans
        pivot = a[k][k]
        ans *= pivot
        for i in range(k+1, n):
            c = a[i][k] / pivot
            for t in range(k+1, n):
                a[i][t] -= c * a[k][t]
    return ans


def prime(p):
    j = 2
    while j*j <= p:
        if p % j == 0:
            return False
        j += 1
    return isinstance(p, int) and p >= 2


def valuation(a, p):
    if not a or not prime(p):
        raise ValueError("valuation needs a nonzero rational and a prime")
    def order(u):
        count = 0
        while u % p == 0:
            u //= p
            count += 1
        return count
    return order(abs(a.numerator)) - order(a.denominator)


def local_diagonal(rows, p):
    """Use only integral-invertible row operations on the current suffix."""
    a = rational(rows)
    h, v = len(a), len(a[0])
    if h < v or not prime(p):
        raise ValueError("invalid local presentation")
    out = []
    for k in range(v):
        candidates = [i for i in range(k, h) if a[i][k]]
        if not candidates:
            raise ValueError("local map loses rank")
        j = min(candidates, key=lambda i: valuation(a[i][k], p))
        a[k], a[j] = a[j], a[k]
        pivot = a[k][k]
        out.append(valuation(pivot, p))
        for i in range(k+1, h):
            c = a[i][k]/pivot
            for t in range(k, v):
                a[i][t] -= c*a[k][t]
    return out


def line_prices(gram, gauges):
    G = rational(gram)
    v = len(G)
    if G != transpose(G):
        raise ValueError("expected a symmetric Gram matrix")
    leading = [F(1)] + [det([r[:k] for r in G[:k]]) for k in range(1, v+1)]
    if min(leading) <= 0:
        raise ValueError("expected positive definite metric")
    prices = [leading[j+1]/leading[j] for j in range(v)]
    for p, rows in gauges.items():
        if len(rows[0]) != v:
            raise ValueError("local presentation has wrong dimension")
        for j, t in enumerate(local_diagonal(rows, p)):
            prices[j] *= F(p)**(-2*t)
    return prices


def maximal_minors(Y):
    n = len(Y[0])
    return {I: det([Y[i] for i in I]) for I in combinations(range(len(Y)), n)}


def content(values):
    values = list(values)
    den = lcm(*(q.denominator for q in values))
    return F(gcd(*(int(q*den) for q in values)), den)


def exact_price(gram, gauges, Y):
    """Independent Q-only check via all minors and their fractional content."""
    Y = rational(Y)
    m = maximal_minors(Y)
    divis = content(m.values())
    if not divis:
        raise ValueError("zero exterior vector")
    D = det(multiply(transpose(Y), multiply(gram, Y)))
    result = D / divis**2
    for p, rows in gauges.items():
        local = content(maximal_minors(multiply(rows, Y)).values())
        result *= F(p)**(-2*(valuation(local,p)-valuation(divis,p)))
    # The pivot basis is the rightmost basis in row order, i.e. colex maximal.
    pivot = max((I for I, a in m.items() if a), key=lambda I: tuple(reversed(I)))
    return result, pivot


def flag_bound(prices, n, pivot=None):
    if not 1 <= n <= len(prices):
        raise ValueError("invalid wedge rank")
    if pivot is None:
        return prod(sorted(prices)[:n])
    if len(pivot) != n or tuple(sorted(set(pivot))) != tuple(pivot):
        raise ValueError("incorrect rank profile")
    return prod(prices[j] for j in pivot)


def rank_profile_bound(prices, n, bands):
    """Least product of grades compatible with suffix-rank intervals.

    bands[i] bounds the number of pivots in rows i,...,v-1 (zero-based).
    Returns a product and a minimizing pivot set, or None if inconsistent.
    """
    v = len(prices)
    if not 1 <= n <= v or len(bands) != v or min(prices) <= 0:
        raise ValueError("invalid flag, rank or intervals")
    if any(not 0 <= lo <= hi <= v-i for i,(lo,hi) in enumerate(bands)):
        raise ValueError("invalid rank interval")
    states = {0: (F(1), ())}
    for i in range(v-1, -1, -1):
        lo, hi = bands[i]
        nxt = {}
        for k, (price, pivots) in states.items():
            for take in (False, True):
                j = k + int(take)
                if lo <= j <= min(hi,n):
                    row = (price*prices[i], (i,)+pivots) if take else (price, pivots)
                    if j not in nxt or row < nxt[j]:
                        nxt[j] = row
        states = nxt
    return states.get(n)
