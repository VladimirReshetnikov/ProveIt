"""Finite checks for the growing-split-level forest theorem. Python 3.9+."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil, comb, exp, isqrt, sqrt, tanh


def fixed_shape(bits, vertex, remaining):
    """Record every fixed child in a height-limited canonical plane tree."""
    if remaining == 0:
        return "*"
    if (bits >> (vertex - 1)) & 1:
        return ()
    return tuple(fixed_shape(bits, 2 * vertex + slot, remaining - 1)
                 for slot in range(2))


def check_split_forest(depth=4, split_level=2):
    interior_count = (1 << depth) - 1
    roots = 1 << split_level
    model_counts = Counter(fixed_shape(bits, 1, depth - split_level)
                           for bits in range(1 << ((1 << (depth - split_level)) - 1)))
    counts = Counter()
    for bits in range(1 << interior_count):
        if bits & ((1 << (roots - 1)) - 1):
            continue
        shapes = tuple(fixed_shape(bits, v, depth - split_level)
                       for v in range(roots, 2 * roots))
        counts[shapes] += 1
    expected = Counter()
    for choices in product(model_counts.items(), repeat=roots):
        shapes = tuple(s for s, _ in choices)
        count = 1
        for _, n in choices:
            count *= n
        expected[shapes] = count
    assert counts == expected
    assert sum(counts.values()) * (1 << (roots - 1)) == 1 << interior_count
    print("Conditional forest enumeration:", 1 << interior_count,
          "automorphisms,", sum(counts.values()), "split automorphisms,",
          len(counts), "ordered outcomes.")


def check_queue_tail():
    counts = {1: 1}
    for n in range(25):
        probability = Fraction(sum(counts.values()), 2**n)
        assert probability == Fraction(comb(n, n // 2), 2**n)
        new = Counter()
        for length, count in counts.items():
            new[length + 1] += count
            if length > 1:
                new[length - 1] += count
        counts = new
    print("Checked the reflection-principle tail at 25 consecutive budgets.")


def sieve(limit):
    primes = bytearray([1]) * (limit + 1)
    primes[:2] = bytes(2)
    for n in range(2, isqrt(limit) + 1):
        if primes[n]:
            start = n*n
            primes[start::n] = bytes(1 + (limit - start) // n)
    return [p for p in range(2, limit+1) if primes[p]]


def check_modular_roots(limit=3500):
    histogram = Counter()
    count = 0
    for p in sieve(limit):
        if p == 2:
            continue
        direct = {a for a in range(p) if ((a*a - 8)**2 - 8) % p == 0}
        children = {a for a in range(p) if (a*a - 8) % p == 0}
        second_level = {a for a in range(p) if (a*a - 8) % p in children}
        assert direct == second_level
        if len(direct) == 4:
            count += 1
            histogram[sum(pow((a+8) % p, (p-1)//2, p) == 1
                          for a in direct)] += 1
    print("Primes up to", limit, "splitting the second iterate of z^2-8:", count)
    print("Numbers split among their four continuation roots:", sorted(histogram.items()))


def check_joint_transform(s=0.5, y=1.5):
    scale = sqrt(2*s)
    limit = exp(-scale / tanh(scale*y/2))
    print("Joint transform at s =", s, "and y =", y, "; limit =", round(limit, 8))
    errors = []
    for roots in [16, 64, 256, 1024, 4096]:
        z = exp(-s/(roots*roots))
        value = 0.0
        for _ in range(ceil(y*roots)):
            value = z*(1 + value*value)/2
        observed = value**roots
        errors.append(abs(observed-limit))
        print("  r =", roots, "transform =", round(observed, 8))
    assert errors[-1] < 0.0005 and errors[-1] < errors[0]


if __name__ == "__main__":
    check_split_forest()
    check_queue_tail()
    check_modular_roots()
    check_joint_transform()
