"""Finite, exact checks of the polynomial specialization and character coefficients.

No third-party modules. Each test compares independent realizations on a finite
domain; the uniform argument is in the accompanying paper.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd


def monic_words(p, degree):
    return (coefficients + (1,) for coefficients in product(range(p), repeat=degree))


def monic_product(p, left, right):
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coefficients[i + j] += a * b
    return tuple(a % p for a in coefficients)


@lru_cache(None)
def proper_products(p, degree):
    """Scan candidate divisor and quotient words by the source convolution test."""
    return {
        monic_product(p, left, right)
        for e in range(1, degree // 2 + 1)
        for left in monic_words(p, e)
        for right in monic_words(p, degree - e)
    }


def distinct_factor_degrees(p, m):
    target = (p - 1,) + (0,) * (m - 1) + (1,)
    degrees = []
    for e in range(1, m + 1):
        reducible = proper_products(p, e)
        for f in monic_words(p, e):
            if f not in reducible and any(
                monic_product(p, f, g) == target for g in monic_words(p, m - e)
            ):
                degrees.append(e)
    return degrees


def quotient_remainder(poly, monic):
    """Integer polynomial division by a monic polynomial, coefficients low first."""
    rem = list(poly)
    quotient = [0] * max(0, len(poly) - len(monic) + 1)
    while len(rem) >= len(monic):
        k = len(rem) - len(monic)
        top = rem[-1]
        quotient[k] = top
        for j, val in enumerate(monic):
            rem[k + j] -= top * val
        rem.pop()
    return quotient, rem


@lru_cache(None)
def cyclotomic(n):
    poly = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            poly, remainder = quotient_remainder(poly, cyclotomic(d))
            assert all(x == 0 for x in remainder)
    return poly


def character_tables(modulus):
    """All homomorphisms of the unit group into phases of order phi(modulus)."""
    units = tuple(x for x in range(modulus) if gcd(x, modulus) == 1)
    one = 1 % modulus
    order = len(units)
    characters = [{one: 0}]
    subgroup = {one}
    for a in units:
        if a in subgroup:
            continue
        powers = [one]
        value = a
        while value not in subgroup:
            powers.append(value)
            value = value * a % modulus
        relative_order = len(powers)
        extensions = []
        for table in characters:
            for b in range(order):
                if relative_order * b % order != table[value]:
                    continue
                extensions.append({
                    h * a_i % modulus: (phase + i * b) % order
                    for h, phase in table.items()
                    for i, a_i in enumerate(powers)
                })
        characters = extensions
        subgroup = set(characters[0])
    assert len(characters) == order
    return characters


def verify_character_sum(modulus):
    tables = character_tables(modulus)
    size = len(tables)
    answer = []
    for a in range(modulus):
        monomials = [0] * size
        if gcd(a, modulus) == 1:
            for table in tables:
                monomials[table[a]] += 1
        # Read the exact sum of roots of unity in Z[X]/Phi_size(X).
        _, rem = quotient_remainder(monomials, cyclotomic(size))
        rem += [0] * max(0, 1 - len(rem))
        assert all(c == 0 for c in rem[1:])
        value = rem[0]
        assert value == (size if a == 1 % modulus else 0)
        answer.append(value)
    return answer


def check_budgets():
    # Divide the inequalities in the paper by L^2 and use L>=8.
    u = Fraction(1, 8)
    assert 28 * (2 + 12*u + 2*u*u) < 120
    assert 44 * (2 + 14*u + 8*u*u) < 180
    assert 120 + 180 + Fraction(11, 10)*u + Fraction(11, 20)*u*u + 1 < 310
    assert 2 * 310 * Fraction(7, 2) + 2 < 2200


def main():
    check_budgets()
    tests = 0
    for p, dmax in [(2, 10), (3, 7), (5, 5), (7, 4)]:
        for m in range(1, dmax + 1):
            degrees = distinct_factor_degrees(p, m)
            for k in [*range(1, 17), 60, 101, 4096]:
                assert sum(e for e in degrees if k % e == 0) == gcd(m, pow(p, k, m) - 1)
                tests += 1
    print(f'Polynomial word vs gcd checks: {tests}')
    sums = {j: verify_character_sum(j) for j in range(1, 49)}
    cases = 0
    for m in range(1, 49):
        divisors = [j for j in range(1, m + 1) if m % j == 0]
        for p in [2, 3, 5, 7, 11, 13, 17]:
            for k in range(1, 13):
                # Use actual computed character sums for the coefficient on the left.
                coeff = sum(sums[j][pow(p, k, j)] for j in divisors)
                assert coeff == gcd(m, pow(p, k, m) - 1)
                cases += 1
    print(f'Exact character-sum vs gcd checks: {cases}')
    print('Four rational constant checks passed.')


if __name__ == '__main__':
    main()
