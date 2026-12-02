#!/usr/bin/env python3
"""Test suite for the reductions of the paper (see ffield.py).

  (1) Theorem 1.1: for a grid of primes p and degrees n, construct an
      irreducible polynomial of degree n over F_p with the reduction and
      confirm irreducibility by Rabin's test, which shares no code with the
      construction.  The number and the degrees of the oracle calls are
      compared with the bounds of the theorem.
  (2) Lemma 3.2: the nonresidues produced have order exactly the q-part of
      |K^*|.
  (3) Lemma 5.1: composed sums of irreducibles of coprime degrees.
  (4) Theorem 1.2: polynomials over F_(p^k) with known factorization are
      refactored through F_p-root finding only.
  (5) Corollary 6.2: quadratic nonresidues, square roots and x^2 + d y^2 = p.

Pure Python; fixed seeds; about one to two minutes.
"""
import random
import sys
from math import log2

from ffield import (Ext, Oracle, PrimeField, artin_schreier_irreducible, compose,
                    cornacchia, factor_over_extension, fpow, irreducible,
                    is_irreducible, kummer_irreducible, nonresidue, pmonic, pmul,
                    prime_powers, ptrim)


def check_construction():
    grid = [(p, range(1, 31)) for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)]
    grid += [(p, range(1, 19)) for p in (97, 101, 257, 1009, 65537)]
    grid += [(p, (2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16)) for p in (10 ** 9 + 7, 2 ** 31 - 1, 2 ** 61 - 1)]
    grid += [(2 ** 127 - 1, (2, 3, 4, 5, 6, 8, 9))]
    total = 0
    worst_calls = 0.0
    worst_deg = 0.0
    for p, degrees in grid:
        Fp = PrimeField(p)
        for n in degrees:
            if max(q for q, _ in prime_powers(n)) > 13 if n > 1 else False:
                continue                      # keeps the stand-in oracle fast
            oracle = Oracle(p)
            f = irreducible(p, n, oracle)
            assert len(f) - 1 == n and f[-1] == 1
            assert is_irreducible(Fp, f), (p, n, f)
            bound_calls = (n + 1) * log2(p)
            bound_deg = max(4, n * (n - 1))
            assert oracle.calls <= bound_calls, (p, n, oracle.calls)
            assert oracle.maxdeg <= bound_deg, (p, n, oracle.maxdeg)
            worst_calls = max(worst_calls, oracle.calls / bound_calls)
            worst_deg = max(worst_deg, oracle.maxdeg / bound_deg)
            total += 1
    print(f'(1) Theorem 1.1: {total} pairs (p, n) constructed and certified irreducible by Rabin\'s test')
    print(f'    oracle calls / bound <= {worst_calls:.3f}; max oracle degree / bound <= {worst_deg:.3f}')


def check_nonresidues():
    cnt = 0
    for p in (3, 5, 7, 11, 13, 17, 31, 41, 73, 97, 193, 257, 12289, 65537, 2 ** 31 - 1, 3 * 2 ** 30 + 1):
        for q in (2, 3, 5, 7, 11, 13):
            if q == p:
                continue
            K, c = nonresidue(p, q, Oracle(p))
            size = p ** K.absdeg
            s, t = 0, size - 1
            while t % q == 0:
                t //= q
                s += 1
            assert s >= 1
            assert fpow(K, c, q ** s) == K.one and fpow(K, c, q ** (s - 1)) != K.one
            cnt += 1
    print(f'(2) Lemma 3.2: {cnt} pairs (p, q); every output generates the q-Sylow subgroup of K^*')


def check_compose():
    cnt = 0
    for p in (2, 3, 5, 7, 101):
        Fp = PrimeField(p)
        for a, b in ((2, 3), (3, 4), (2, 5), (4, 5), (3, 5), (2, 9), (4, 9)):
            parts = []
            for d in (a, b):
                (q, e), = prime_powers(d)
                parts.append(artin_schreier_irreducible(p, e) if q == p
                             else kummer_irreducible(p, q, e, Oracle(p)))
            h = compose(p, parts[0], parts[1])
            assert len(h) - 1 == a * b and is_irreducible(Fp, h)
            cnt += 1
    print(f'(3) Lemma 5.1: {cnt} composed sums of coprime degrees are irreducible')


def random_irreducible(K, d, rng):
    """Independent of the reductions: random search plus Rabin's test."""
    while True:
        f = [K.from_coords([rng.randrange(K.p) for _ in range(K.absdeg)]) for _ in range(d)] + [K.one]
        if is_irreducible(K, f):
            return f


def check_extension_factoring():
    rng = random.Random(1970)
    cnt = 0
    calls = 0
    for p, k in ((2, 2), (2, 3), (2, 5), (3, 2), (3, 3), (5, 2), (7, 3), (101, 2), (65537, 2), (10 ** 9 + 7, 3)):
        Fp = PrimeField(p)
        g = irreducible(p, k)
        K = Ext(Fp, g)
        for trial in range(6):
            pieces = {}
            deg = 0
            while deg < 9:
                d = rng.choice([1, 1, 2, 2, 3])
                h = tuple(random_irreducible(K, d, rng))
                mult = rng.choice([1, 1, 1, 2, p if p <= 3 else 1])
                pieces[h] = pieces.get(h, 0) + mult
                deg += d * mult
            lead = K.from_coords([rng.randrange(1, p)] + [rng.randrange(p) for _ in range(k - 1)])
            f = [lead]
            for h, m in pieces.items():
                for _ in range(m):
                    f = pmul(K, f, list(h))
            oracle = Oracle(p)
            got_lead, got = factor_over_extension(K, f, oracle)
            assert got_lead == lead
            assert {tuple(h): m for h, m in got} == pieces, (p, k, trial)
            assert oracle.maxdeg <= len(f) - 1
            calls += oracle.calls
            cnt += 1
    print(f'(4) Theorem 1.2: {cnt} polynomials over ten extension fields refactored exactly '
          f'({calls} root-finding calls over F_p in total)')


def check_arithmetic_corollaries():
    cnt = 0
    for p in (5, 13, 17, 29, 97, 193, 257, 7681, 12289, 65537, 10 ** 9 + 7, 2 ** 61 - 1, 2 ** 89 - 1,
              2 ** 127 - 1, 3 * 2 ** 30 + 1, 15 * 2 ** 27 + 1):
        oracle = Oracle(p)
        K, c = nonresidue(p, 2, oracle)
        if K.absdeg == 1:
            assert pow(c, (p - 1) // 2, p) == p - 1                 # quadratic nonresidue
            assert oracle.calls <= log2(p) and oracle.maxdeg <= 2
        for a in (2, 3, 5, 6, 7, 10, 11):
            r = Oracle(p).roots([(-a) % p, 0, 1])
            assert (len(r) == 2) == (pow(a, (p - 1) // 2, p) == 1)
            assert all(x * x % p == a % p for x in r)
        for d in (1, 2, 3, 7, 11, 19, 43, 67, 163):
            if d >= p:
                continue
            sol = cornacchia(p, d, Oracle(p))
            if p < 20000:                                           # brute-force comparison
                brute = any(x * x + d * y * y == p for x in range(int(p ** 0.5) + 2)
                            for y in range(int((p / d) ** 0.5) + 2))
                assert (sol is not None) == brute, (p, d)
            if sol is not None:
                assert sol[0] ** 2 + d * sol[1] ** 2 == p
                cnt += 1
    print(f'(5) Corollary 6.2: nonresidues and square roots verified; {cnt} representations p = x^2 + d y^2 found')


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    check_construction()
    check_nonresidues()
    check_compose()
    check_extension_factoring()
    check_arithmetic_corollaries()
    print('OK')
