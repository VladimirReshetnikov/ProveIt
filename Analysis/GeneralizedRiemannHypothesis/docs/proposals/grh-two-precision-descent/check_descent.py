#!/usr/bin/env python3
"""Exact finite checks for two-precision descent. Python 3.9+, no dependencies."""
from collections import Counter
from itertools import product


def partitions(n, cap):
    """All cyclic-summand length lists of total length n with largest part ≤ cap."""
    if n == 0:
        yield ()
        return
    for first in range(1, min(n, cap) + 1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def truncated_length(shape, k):
    return sum(min(k, part) for part in shape)


def exponent(shape):
    return max(shape, default=0)


def rank(shape, e):
    length = sum(shape)
    if length == 0:
        return 0
    return 1 - exponent(shape) + sum(min(j, e) for j in range(1, length + 1))


def check_profiles():
    counts = Counter()
    for e in range(1, 9):
        shapes = [p for n in range(13) for p in partitions(n, e)]
        data = [(p, sum(p), exponent(p), rank(p, e),
                 tuple(truncated_length(p, k) for k in range(e + 1))) for p in shapes]
        counts["profiles"] += len(data)
        for _, length, a, old_rank, cuts in data:
            assert cuts[a] == length
            for _, new_length, b, new_rank, new_cuts in data:
                counts["ordered comparisons"] += 1
                if new_length > length or new_cuts[a] >= cuts[a]:
                    continue
                counts["admissible strict steps"] += 1
                assert new_rank < old_rank
                if new_length == length:
                    counts["equal-length strict steps"] += 1
                    assert b > a
    return counts


def kernel_of_equations(modulus, condition):
    return {v for v in product(range(modulus), repeat=2) if condition(*v)}


def check_pencil():
    # At exponent two, gamma=pI and phi(x,y)=(y,0). Every unit is good.
    for p in [2, 3, 5, 7]:
        mod = p * p
        for u in range(mod):
            if u % p == 0:
                continue
            for m in [p, mod]:
                old = kernel_of_equations(m, lambda x, y: p*x % m == p*y % m == 0)
                new = kernel_of_equations(m, lambda x, y: (u*p*x-y) % m == u*p*y % m == 0)
                assert len(old) == p**2
                assert new == {(x, (u*p*x) % m) for x in range(m)}
                if m == p:
                    assert len(new) < len(old)
                else:
                    assert len(new) == len(old)
                    assert all((p*x) % m == (p*y) % m == 0 for x, y in old)
                    assert any((p*x) % m for x, _ in new)
    # Old-exponent-only tests can cycle if the top bound is dropped.
    for old, new in [((1, 1), (3,)), ((3,), (1, 1))]:
        assert truncated_length(new, exponent(old)) < sum(old)


def check_cardinality():
    # disjoint exceptional unit sets attain the combinatorial endpoint below.
    for r in range(1, 50):
        q = 4*r + 1
        first = set(range(1, 2*r + 1))
        second = set(range(2*r + 1, 4*r + 1))
        assert first | second | {0} == set(range(q))
        assert (set(range(q + 1)) - first - second - {0}) == {q}
    # This finite-set endpoint says nothing about which exceptional sets
    # can arise in the arithmetic construction.


if __name__ == "__main__":
    for label, value in check_profiles().items():
        print(f"{label}: {value:,}")
    check_pencil()
    check_cardinality()
    print("All profile, local-pencil and residue-count checks passed.")
