"""Exact checks for the prime-power perturbation and extremal envelope lemmas.

Uses the monic-word enumeration in ProveIt's PolynomialCode.lean, with a
separate modular-polynomial division check for the degree budget. The output
records finite tests. All routine arithmetic is exact.
"""

from functools import cache
from itertools import product
from math import gcd, isqrt, prod


def bit_log(x):
    assert x >= 1
    return x.bit_length() - 1


def primes(x):
    return [p for p in range(2, x + 1)
            if all(p % j for j in range(2, isqrt(p) + 1))]


@cache
def coeffs(p, d, a):
    return tuple((a // p**j) % p for j in range(d)) + (1,)


@cache
def scan_divides(p, e, a, d, w):
    """Coefficient convolution and exhaustive monic quotient enumeration."""
    if e > d:
        return False
    f = coeffs(p, e, a)
    expected = coeffs(p, d, w)
    for b in range(p**(d - e)):
        g = coeffs(p, d - e, b)
        if all(sum(f[i] * g[j - i]
                   for i in range(max(0, j + 1 - len(g)), min(j + 1, len(f)))) % p
               == expected[j] for j in range(d + 1)):
            return True
    return False


@cache
def scan_irred(p, e, a):
    return all(not scan_divides(p, t, b, e, a)
               for t in range(1, e) for b in range(p**t))


def divide_monic(f, g, p):
    """Independent word-array monic long division, returning (quotient, rem)."""
    v = list(f)
    q = [0] * max(0, len(f) - len(g) + 1)
    for k in reversed(range(len(q))):
        q[k] = v[k + len(g) - 1]
        for i, a in enumerate(g):
            v[k + i] = (v[k + i] - q[k] * a) % p
    return tuple(q), tuple(v[:len(g) - 1])


def scan_degree(p, m, k):
    word = p - 1
    residual = coeffs(p, m, word)
    total = 0
    for e in range(1, m + 1):
        if k % e:
            continue
        for a in range(p**e):
            if scan_irred(p, e, a) and scan_divides(p, e, a, m, word):
                residual, remainder = divide_monic(residual, coeffs(p, e, a), p)
                assert not any(remainder)
                total += e
                assert total + len(residual) - 1 == m and residual[-1] == 1
    return total


def higher_powers(n):
    pairs = []
    for p in primes(isqrt(2 * n)):
        v = p * p
        while v <= 2 * n:
            pairs.append((v, p))
            v *= p
    return sorted(pairs)


def difference(n, m, weights):
    def packet(y):
        prime_part = prod(p**gcd(m, p - 1) for p in primes(y))
        higher = prod(p**c for (v, p), c in weights if v <= y)
        return prime_part * higher

    return bit_log(packet(2 * n)) - 2 * bit_log(packet(n))


def exact_envelopes(n, m):
    pairs = higher_powers(n)
    low = difference(n, m, [(z, m if z[0] <= n else 0) for z in pairs])
    high = difference(n, m, [(z, 0 if z[0] <= n else m) for z in pairs])
    return low, high


def main():
    scan_count = 0
    for p, degrees in ((2, 6), (3, 4), (5, 3), (7, 3)):
        for m in range(1, degrees + 1):
            for k in range(1, 7):
                r = scan_degree(p, m, k)
                assert 0 <= r <= m
                if k == 1:
                    assert r == gcd(m, p - 1)
                scan_count += 1
    print(f"{scan_count} monic word scans satisfied the degree budget and linear specialization")

    extrema_count = 0
    for n in range(2, 23):
        for m in (1, 2):
            pairs = higher_powers(n)
            values = [difference(n, m, list(zip(pairs, weights)))
                      for weights in product(range(m + 1), repeat=len(pairs))]
            low, high = exact_envelopes(n, m)
            assert (min(values), max(values)) == (low, high)
            assert high - low <= m * isqrt(2 * n) * (2 * n).bit_length() + 2
            extrema_count += len(values)
    print(f"{extrema_count} assignments on 42 boxes attained the two prescribed envelope corners")

    for n in (100, 137, 255, 256, 257, 1024):
        for m in (1, 2, 7, 16):
            lo, hi = exact_envelopes(n, m)
            tau = sum(m % j == 0 for j in range(1, m + 1))
            L = (2 * n).bit_length()
            cheap = (2 * n - 1) * tau * L + m * isqrt(2 * n) * L + 2
            assert max(abs(lo), abs(hi)) <= cheap
    print("24 larger boxes satisfied the divisor prefilter on both extreme assignments")

    m, n = 101, 2**78
    L = (2 * n).bit_length()
    new = (2 * n - 1) * 2 * L + m * isqrt(2 * n) * L + 2
    allowed = isqrt(n) * 4000 * (m + 1)**4 * L**2
    old_test = m*m*n <= 4_000_000 * (m + 1)**8 * L**2
    assert not old_test and 15 * new <= allowed
    print(f"m=101, n=2^78: divisor bound {new}, signed allowance {allowed}")


if __name__ == "__main__":
    main()
