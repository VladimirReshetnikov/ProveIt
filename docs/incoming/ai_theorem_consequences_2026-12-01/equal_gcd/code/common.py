"""Shared helpers for the equal-gcd verification scripts (pure Python)."""
from math import gcd
from itertools import combinations


def factor(n):
    """Prime factorisation of n >= 1 as a dict {p: exponent}."""
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def S(n):
    """The prime-power set S(n) = {(p, j) : p^j divides n} of the paper."""
    return frozenset((p, j) for p, e in factor(n).items() for j in range(1, e + 1))


def big_omega(n):
    return sum(factor(n).values())


def is_gcd_sunflower(nums):
    """True iff the (distinct) integers in nums have all pairwise gcds equal."""
    g = {gcd(a, b) for a, b in combinations(nums, 2)}
    return len(g) == 1


def is_set_sunflower(sets):
    """True iff the (distinct) sets have all pairwise intersections equal."""
    c = {a & b for a, b in combinations(sets, 2)}
    return len(c) == 1


def gcd_sunflowers(N, r):
    """All r-subsets of {1..N} with equal pairwise gcd, as sorted tuples.

    Such a subset is d*{m_1..m_r} with the m_i pairwise coprime, so we
    enumerate pairwise coprime r-subsets of {1..N//d} for every d.
    """
    out = []

    def extend(cur, start, M, d):
        if len(cur) == r:
            out.append(tuple(d * m for m in cur))
            return
        for m in range(start, M + 1):
            if all(gcd(m, c) == 1 for c in cur):
                cur.append(m)
                extend(cur, m + 1, M, d)
                cur.pop()

    for d in range(1, N // r + 1):  # need r distinct multiples of d up to N
        extend([], 1, N // d, d)
    return out


def primes_up_to(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    return [i for i in range(n + 1) if sieve[i]]
