#!/usr/bin/env python3
"""Exact finite checks. Run python3 verify.py (Python 3.10 or newer)."""

from collections import Counter
from fractions import Fraction
from math import comb, prod


def alternating_moments(law, k):
    return [
        sum((-1 if x % 2 else 1) * x**j * probability for x, probability in law.items())
        for j in range(k)
    ]


def variance(law):
    mean = sum(x * probability for x, probability in law.items())
    return sum((x - mean) ** 2 * probability for x, probability in law.items())


def walsh_transform(values):
    """In-place unnormalized Walsh transform, with character (-1)^<s,x>."""
    stride = 1
    while stride < len(values):
        for start in range(0, len(values), 2 * stride):
            for i in range(start, start + stride):
                a, b = values[i], values[i + stride]
                values[i], values[i + stride] = a + b, a - b
        stride *= 2


def check_lift():
    # Per-word multiplicities on the five-dimensional base cube. The
    # induced counts in layers 0,1,4,5 are respectively 3,5,5,3.
    d, k = 5, 3
    multiplicities = [3, 1, 0, 0, 1, 3]
    label_bits = (max(multiplicities) - 1).bit_length()
    raw_bits = k * label_bits
    n = d + 2 * raw_bits
    mask, block_mask = (1 << raw_bits) - 1, (1 << k) - 1

    # Build C by testing membership at every vertex in the *ambient* cube.
    indicator = [0] * (1 << n)
    weights = Counter()
    for vertex in range(1 << n):
        base = vertex & ((1 << d) - 1)
        raw = (vertex >> d) & mask
        complement = vertex >> (d + raw_bits)
        if (raw ^ complement) != mask:
            continue
        color = 0
        for bit in range(label_bits):
            block = (raw >> (k * bit)) & block_mask
            color |= (block.bit_count() % 2) << bit
        if color < multiplicities[base.bit_count()]:
            indicator[vertex] = 1
            weights[vertex.bit_count()] += 1

    fiber_size = 1 << (raw_bits - label_bits)
    expected = {
        j + raw_bits: comb(d, j) * m * fiber_size
        for j, m in enumerate(multiplicities) if m
    }
    assert dict(weights) == expected
    size = sum(indicator)
    law = {weight: Fraction(count, size) for weight, count in weights.items()}
    assert alternating_moments(law, k) == [0] * k

    walsh_transform(indicator)
    assert indicator[0] == size
    degree = max(mask.bit_count() for mask, coefficient in enumerate(indicator) if coefficient)
    assert degree == n - k
    assert all(coefficient == 0 for mask, coefficient in enumerate(indicator) if mask.bit_count() > n - k)
    print(f'Lift: N={n}, |C|={size}, layer counts={dict(sorted(weights.items()))}')
    print(f'All {1<<n} integer Walsh coefficients checked; degree={degree}=N-{k}.')


def knot_law(knots):
    """Barycentric magnitudes; integer parity must alternate along the knots."""
    assert all(a < b and (b - a) % 2 for a, b in zip(knots, knots[1:]))
    masses = {
        x: Fraction(1, prod(abs(x - y) for y in knots if y != x)) for x in knots
    }
    total = sum(masses.values())
    return {x: mass / total for x, mass in masses.items()}


def check_sparse_laws():
    # 0,1,2,3 followed by k-3 well-separated far knots. Odd R makes
    # the parity of x_(3+t)=3+t*R agree with its index 3+t.
    for k in range(4, 11):
        for r in (5, 11, 101, 1001, 10001):
            knots = [0, 1, 2, 3] + [3 + t * r for t in range(1, k - 2)]
            law = knot_law(knots)
            assert sum(law.values()) == 1
            assert all(p > 0 for p in law.values())
            assert alternating_moments(law, k) == [0] * k
            sign_variance = 4 * variance(law)
            assert sign_variance > 3
    print('Verified orders 4 through 10 at five spacings, up to R=10001.')


def check_codimension_four():
    # Compare direct moment computation with the simplified variance law.
    for d in (4, 6, 20, 100, 1_000, 1_000_000, 10**30):
        law = knot_law([0, 1, 2, 3, d])
        assert alternating_moments(law, 4) == [0] * 4
        assert sum(x * p for x, p in law.items()) == Fraction(3 * (d - 2), 2 * d - 5)
        excess = 4 * variance(law) - 3
        assert excess == Fraction(3 * (4 * d - 13), (2 * d - 5) ** 2)
        if d in (20, 100, 1_000):
            print(f'  d={d}: 4 Var - 3 = {excess}, d(4 Var - 3) = {d * excess}')
    print('Verified the five-knot variance formula through d=10^30.')


if __name__ == '__main__':
    check_lift()
    check_sparse_laws()
    check_codimension_four()
