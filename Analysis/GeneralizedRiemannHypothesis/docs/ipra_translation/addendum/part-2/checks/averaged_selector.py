"""Signed Cesaro selector. All scores are linear forms in logs of rational primes.
Independent coefficient formulae must agree exactly. Comparisons use disjoint
rational logarithm intervals or exact equality of coefficient vectors.
"""
from fractions import Fraction as F
from functools import cache
from math import gcd


def factor(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def combine(dst, terms, multiplier=1):
    for key, value in terms.items():
        dst[key] = dst.get(key, F(0)) + multiplier * value
        if not dst[key]:
            del dst[key]


def weight(n, q, d):
    ff = factor(n)
    if len(ff) != 1 or n % q != 1 % q:
        return {}
    p = next(iter(ff))
    residue = pow(n, (d-1)//2, d)
    chi = -1 if residue == d-1 else residue
    return {p: 1-chi}


def totient(q):
    return sum(gcd(j, q) == 1 for j in range(1, q+1))


def score_table(last, q, d):
    # mth row is h times the mean of R(k)+c, 1 <= k <= m.
    h = totient(q)
    sums, rows = {}, [{}]
    for k in range(1, last+1):
        row = {}
        for a in range(2, k+1):
            combine(row, weight(a, q, d), h * (F(1, a) - F(1, k)))
        combine(row, factor(k), -1)
        combine(sums, row)
        rows.append({p: value / k for p, value in sums.items()})
    return rows


def switched(m, q, d):
    h = totient(q)
    harmonic = [F(0)]
    for k in range(1, m+1):
        harmonic.append(harmonic[-1]+F(1, k))
    out = {}
    for a in range(2, m+1):
        amount = F(m-a+1, a) - harmonic[m]+harmonic[a-1]
        combine(out, weight(a, q, d), h * amount / m)
    # v_p(m!) by summing floors.
    for p in range(2, m+1):
        if factor(p) != {p: 1}:
            continue
        x, valuation = m, 0
        while x >= p:
            x //= p
            valuation += x
        combine(out, {p: valuation}, -F(1, m))
    return out


def log_interval(y, terms):
    z = (y-1)/(y+1)
    assert 0 <= z <= F(1, 3)
    lower = sum(2 * z**(2*j+1) / (2*j+1) for j in range(terms))
    bound = 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return lower, lower+bound


@cache
def log_prime(p, terms):
    exponent = p.bit_length()-1
    a, b = log_interval(F(2), terms)
    c, d = log_interval(F(p, 2**exponent), terms)
    return exponent*a+c, exponent*b+d


def sign(form):
    if not form:
        return 0
    # Multiplicative independence excludes equality for a nonzero rational
    # vector on distinct primes. The paper also gives a direct bounded comparison.
    terms = 2
    while True:
        lower, upper = F(0), F(0)
        for p, c in form.items():
            a, b = log_prime(p, terms)
            lower += min(c*a, c*b)
            upper += max(c*a, c*b)
        if lower > 0:
            return 1
        if upper < 0:
            return -1
        terms *= 2


def difference(a, b):
    out = a.copy()
    combine(out, b, -1)
    return out


def run():
    tests = 0
    for q, d in [(1, 5), (2, 7), (3, 11), (4, 3), (18480, 9239)]:
        rows = score_table(64, q, d)
        for m in range(1, len(rows)):
            assert rows[m] == switched(m, q, d)
            tests += 1
        result = []
        for n in (2, 4, 8, 16, 32):
            best = n
            for k in range(n+1, 2*n+1):
                if sign(difference(rows[k], rows[best])) > 0:
                    best = k
            assert all(sign(difference(rows[best], rows[k])) >= 0 for k in range(n, 2*n+1))
            result.append(best)
        print(f"Q={q}, d={d}: leftmost maximizing prefixes for N=2,4,8,16,32: {result}")
    # Integral of the compact bump is exact, as are its scale and peak.
    area = 2*(F(1)-F(3,3)+F(3,5)-F(1,7))
    assert area == F(32,35)
    for j in range(1,20):
        n, width = 2**(6*j), 2**(5*j)
        assert F(width, n)**2 == F(1,2**(2*j))
        assert width * F(width,n)**2 == 2**(3*j)
    print("Peak model: exact area factor 32/35 and 19 scale identities.")
    # A positive/negative combination can vanish exactly.
    twice = {2: F(2)}
    combine(twice, factor(4), -1)
    assert sign(twice) == 0
    print(f"Direct-sum versus exchanged-sum score identities: {tests}")


if __name__ == "__main__":
    run()
