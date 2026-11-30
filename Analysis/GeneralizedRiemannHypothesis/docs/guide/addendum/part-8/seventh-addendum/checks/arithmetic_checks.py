"""Finite examples for Theorem A and the J17 character convention (standard Python)."""

from fractions import Fraction
from itertools import product
from math import gcd


def rank_mod_prime(rows, prime):
    rows = [row[:] for row in rows]
    rank = 0
    for column in range(len(rows[0])):
        pivot = next((j for j in range(rank, len(rows)) if rows[j][column] % prime), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = pow(rows[rank][column], -1, prime)
        rows[rank] = [(inverse * x) % prime for x in rows[rank]]
        for j in range(rank + 1, len(rows)):
            scale = rows[j][column]
            rows[j] = [(x - scale * y) % prime for x, y in zip(rows[j], rows[rank])]
        rank += 1
    return rank


def ramified_rank(order, factors):
    points = list(product(range(order), repeat=factors))
    index = {point: i for i, point in enumerate(points)}
    columns = []
    for point in points:
        column = [0] * len(points)
        for shifts in product((0, 1), repeat=factors):
            translated = tuple((x + step) % order for x, step in zip(point, shifts))
            column[index[translated]] += (-1) ** sum(shifts)
        columns.append(column)
    rank = rank_mod_prime(columns, 101)
    assert rank == (order - 1) ** factors
    assert Fraction(rank, len(points)) == Fraction(order - 1, order) ** factors
    return rank


def powers(base, modulus):
    assert gcd(base, modulus) == 1
    result = []
    value = 1
    while value not in result:
        result.append(value)
        value = (value * base) % modulus
    assert value == 1
    return result


def mark_example():
    p, q, q1 = 31, 56, 1792
    small_order = len(powers(-p, q))
    big_order = len(powers(-p, q1))
    kernel = {x for x in range(q1) if x % q == 1 and gcd(x, q1) == 1}
    stabilizer = powers(p**2, q1)

    def prime_class(x):
        return min(x * t % q1 for t in stabilizer)

    fibers = {}
    for x in sorted(kernel):
        fibers.setdefault(prime_class(x), []).append(x)
    selected = set()
    for label, indices in fibers.items():
        others = {prime_class(x * pow(-p, small_order, q1)) for x in indices}
        assert len(others) == 1
        other = others.pop()
        assert other in fibers and label != other
        selected.add(min(label, other))
        assert len(indices) == big_order // (2 * small_order)
    assert len(selected) * big_order == len(kernel) * small_order
    assert sum(len(fibers[x]) for x in selected) * 2 == len(kernel)
    return small_order, big_order, len(kernel), len(selected)


if __name__ == "__main__":
    for order, factors in [(3, 2), (4, 3)]:
        print(f"Regular scaling orbit t={order}, f={factors}, rank={ramified_rank(order, factors)}")
    print("Exceptional toy modulus (o0, o, n_a, marked primes)", mark_example())
    assert pow(5, 2, 13) == 12 and pow(5, -1, 13) == 8
    print("Class-group action 5, induced Hom action 8 modulo 13")
