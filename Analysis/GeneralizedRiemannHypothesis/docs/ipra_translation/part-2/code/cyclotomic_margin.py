"""Exact tests for the quadratic-character arithmetic in the margin at one.

Test examples are the primitive Legendre characters at odd primes, alongside
products of characters of relatively prime conductors 4, 5 and 8.
No floating-point approximation to an L-value enters these checks.
"""
from functools import lru_cache
from math import gcd, lcm


def trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def monic_division(p, f):
    r = list(p)
    q = [0] * max(1, len(p) - len(f) + 1)
    while len(r) >= len(f) and r != [0]:
        k, c = len(r) - len(f), r[-1]
        q[k] = c
        for i, a in enumerate(f):
            r[k + i] -= c * a
        trim(r)
    return trim(q), r


@lru_cache(None)
def cyclotomic(q):
    poly = [-1] + [0] * (q - 1) + [1]
    for d in range(1, q):
        if q % d == 0:
            poly, remainder = monic_division(poly, cyclotomic(d))
            assert remainder == [0]
    return tuple(poly)


def mul(p, q, modulus):
    coeff = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            coeff[i + j] += x * y
    return monic_division(trim(coeff), modulus)[1]


def unit(a, conductor, inverse):
    if not inverse:
        return [1] * a
    b = pow(a, -1, conductor)
    coeff = [0] * conductor
    for j in range(b):
        coeff[(j * a) % conductor] += 1
    return trim(coeff)


def legendre(p):
    def value(a):
        residue = pow(a % p, (p - 1) // 2, p)
        return -1 if residue == p - 1 else residue
    return value


def check_character(q, chi):
    residues = [a for a in range(1, q) if gcd(a, q) == 1]
    assert sum(chi(a) for a in residues) == 0
    if chi(q - 1) == -1:
        weighted_sum = sum(a * chi(a) for a in residues)
        assert weighted_sum != 0
        return "odd signed sum", weighted_sum
    modulus = cyclotomic(q)
    u, inv = [1], [1]
    for a in residues:
        pos, neg = unit(a, q, False), unit(a, q, True)
        assert mul(pos, neg, modulus) == [1]
        if chi(a) < 0:
            pos, neg = neg, pos
        u, inv = mul(u, pos, modulus), mul(inv, neg, modulus)
    assert mul(u, inv, modulus) == [1]
    length = max(len(u), len(inv))
    trace = [(u[i] if i < len(u) else 0) + (inv[i] if i < len(inv) else 0)
             for i in range(length)]
    trace = trim(trace)
    assert len(trace) == 1 and trace[0] >= 3
    return "even unit trace", trace[0]


def check_fourier(q, order, exponent):
    """Check the full DFT table and Gauss norm in Z[zeta_lcm(q,order)].

    exponent(a) returns None off the unit group and an exponent modulo order
    otherwise. Primitivity is tested here through the resulting DFT table.
    """
    period = lcm(q, order)
    modulus = cyclotomic(period)

    def vector(n, conjugate=False, shift=0):
        coeff = [0] * period
        for a in range(q):
            c = exponent(a)
            if c is not None:
                power = c * (period // order) + n * a * (period // q)
                if conjugate:
                    power = -power
                coeff[(power + shift) % period] += 1
        return monic_division(trim(coeff), modulus)[1]

    tau = vector(1)
    assert mul(tau, vector(1, conjugate=True), modulus) == [q]
    for n in range(q):
        c = exponent(n)
        expected = [0] if c is None else vector(1, shift=-c * (period // order))
        assert vector(n) == expected


def main():
    chi4 = lambda x: (0, 1, 0, -1)[x % 4]
    chi8 = lambda x: (0, 1, 0, -1, 0, -1, 0, 1)[x % 8]
    cases = [(p, legendre(p)) for p in (3,5,7,11,13,17,19,23,29,31,37,41,43)]
    cases += [(4, chi4), (8, chi8), (8, lambda x: chi4(x)*chi8(x)),
              (12, lambda x: chi4(x)*legendre(3)(x)),
              (20, lambda x: chi4(x)*legendre(5)(x)),
              (40, lambda x: chi8(x)*legendre(5)(x))]
    for q, chi in cases:
        check_fourier(q, 2, lambda a: {0: None, 1: 0, -1: 1}[chi(a)])
        label, result = check_character(q, chi)
        print(f"q={q:2d}  {label}: {result}")
    check_fourier(5, 4, lambda a: {0: None, 1: 0, 2: 1, 4: 2, 3: 3}[a % 5])
    print(f"Passed {len(cases)} real character presentations and one quartic DFT.")


if __name__ == "__main__":
    main()
