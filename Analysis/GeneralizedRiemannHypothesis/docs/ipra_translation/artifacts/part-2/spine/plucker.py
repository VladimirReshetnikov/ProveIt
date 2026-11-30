#!/usr/bin/env python3
"""Exact exterior-coordinate example in Z[a,t]/(a^3-2), with a real cube root of 2.

Each polynomial is a dictionary from (power of a, power of t) to coefficient.
The symbol t is free. All identities therefore hold for every complex t.
Run with Python 3.10+.
"""
from fractions import Fraction
from itertools import combinations, permutations


def monomial(a_power=0, t_power=0, coefficient=1):
    return {(a_power % 3, t_power): coefficient * 2 ** (a_power // 3)} if coefficient else {}


def add(*terms):
    result = {}
    for term in terms:
        for exponent, coefficient in term.items():
            result[exponent] = result.get(exponent, 0) + coefficient
    return {exp: c for exp, c in result.items() if c}


def mul(left, right):
    return add(*(monomial(i + k, j + l, x * y)
                 for (i, j), x in left.items()
                 for (k, l), y in right.items()))


def multiply(*terms):
    result = monomial()
    for term in terms:
        result = mul(result, term)
    return result


def det(rows):
    order = len(rows)
    terms = []
    for permutation in permutations(range(order)):
        inversions = sum(permutation[i] > permutation[j]
                         for i in range(order) for j in range(i + 1, order))
        terms.append(multiply(monomial(coefficient=(-1) ** inversions),
                              *(rows[i][j] for i, j in enumerate(permutation))))
    return add(*terms)


def exterior_coordinates(columns):
    return [det([[column[i] for column in columns] for i in indices])
            for indices in combinations(range(len(columns[0])), len(columns))]


def rational_norm(element):
    """Determinant of multiplication on the ordered basis 1,a,a^2."""
    if any(j for i, j in element):
        raise ValueError("free parameter remains in element")
    products = [mul(element, monomial(a_power=i)) for i in range(3)]
    rows = [[monomial(coefficient=product.get((i, 0), 0)) for product in products]
            for i in range(3)]
    return det(rows)


def root_sizes(coefficients, prime):
    """Max and mean log_p modulus of roots of f, in increasing degree order."""
    def valuation(integer):
        count = 0
        while integer % prime == 0:
            integer //= prime
            count += 1
        return count
    degree = len(coefficients) - 1
    leading = valuation(coefficients[-1])
    exponents = [Fraction(leading - valuation(c), degree - j)
                 for j, c in enumerate(coefficients[:-1]) if c != 0]
    return max(exponents), Fraction(leading - valuation(coefficients[0]), degree)


def check():
    one, zero, a, t = monomial(), {}, monomial(1), monomial(t_power=1)
    y1 = [one, zero, zero, a]
    y2 = [t, one, zero, mul(a, t)]
    z_bad = [add(x, y) for x, y in zip(y1, y2)]
    z_good = [zero, zero, one, zero]

    attempts = [exterior_coordinates([y1, y2, z]) for z in [z_bad, z_good]]
    assert attempts[0] == [zero] * 4
    plucker = attempts[1]
    assert plucker == [one, zero, zero, a]
    assert any(j for coordinate in y2 for _, j in coordinate)
    assert all(not j for minor in plucker for _, j in minor)
    # At the marked real embedding every surviving minor is real.
    gram = add(*(mul(p, p) for p in plucker))
    assert gram == add(one, monomial(2))
    difference = add(gram, monomial(coefficient=-1))
    assert multiply(difference, difference, difference) == monomial(coefficient=4)
    assert rational_norm(gram) == monomial(coefficient=5)

    # The naive Hermitian expression would give the same real value at each
    # embedding (every cube root of 2 has equal modulus). It cannot give the
    # rational norm, since (1+a^2)^3 = 5+6a+3a^2, distinct from 5.
    naive_norm = multiply(gram, gram, gram)
    assert naive_norm == add(monomial(coefficient=5), monomial(1, coefficient=6),
                             monomial(2, coefficient=3))
    assert naive_norm != rational_norm(gram)
    # A determinant-changing, t-dependent rescaling must fail the same test.
    contaminated = exterior_coordinates([y1, y2, [mul(t, v) for v in z_good]])
    assert any(j for minor in contaminated for _, j in minor)
    f = [-5, 3, -3, 1]
    assert root_sizes(f, 5) == (0, Fraction(-1, 3))
    assert root_sizes(f, 3) == (0, 0)
    assert root_sizes([-2, 0, 1], 2) == (Fraction(-1, 2), Fraction(-1, 2))
    assert root_sizes([-1, 0, 2], 2) == (Fraction(1, 2), Fraction(1, 2))
    print("At 5 the maximal log_5 size is 0; the signed mean is -1/3")
    print("Common completion: first label dependent, second label independent")
    print("Maximal minors: 1, 0, 0, a with a^3=2; free parameter t cancels")
    print("Marked Gram: 1+a^2; eliminant (X-1)^3-4; rational norm 5")
    print("Rejected Hermitian-at-every-embedding norm and nonconstant rescaling")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
