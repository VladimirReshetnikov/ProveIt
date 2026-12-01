#!/usr/bin/env python3
"""Verify the depth floor, joint two-slot floor and physical phase extraction.

Run from any directory with verify_optics.py beside this file. All tests use
integers or fractions. A nonunit norm cancels when forming projector weights.
"""

from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, prod

from verify_optics import (Gaussian, ONE, ZERO, antisymmetric, character, eye,
                           optical_polynomial, permanent, tensor, weight_numerator)


def partitions(n, bound):
    if n == 0:
        yield ()
        return
    for b in range(min(n, bound), 0, -1):
        for rest in partitions(n-b, b):
            yield (b,) + rest


def packed(n, b):
    q, r = divmod(n, b)
    return (b,)*q + ((r,) if r else ())


def transversal_counts(sizes):
    """Count subsets meeting each block in at most one position."""
    coeff = [1]
    for s in sizes:
        coeff = [v + w for v, w in zip(coeff+[0], [0]+[s*t for t in coeff])]
    return coeff


def predicted_transversals(n, b, k):
    q, r = divmod(n, b)
    ordinary = comb(q, k)*b**k
    return ordinary + (r*comb(q, k-1)*b**(k-1) if k else 0)


def wedge(labels):
    return {tuple(labels[i] for i in p): a for p, a in antisymmetric(len(labels)).items()}


def wedges(blocks):
    state = {(): ONE}
    for block in blocks:
        state = tensor(state, wedge(block))
    return state


def label_blocks(n, b, d):
    """Consecutive blocks of a cyclic, d-letter word."""
    blocks, start = [], 0
    for length in packed(n, b):
        blocks.append(tuple(i % d for i in range(start, start+length)))
        start += length
    return blocks


def physical_average(state, n, k):
    norm = character(state, tuple(range(n))).re
    total = sum(weight_numerator(state, n, s)
                for s in combinations(range(n), k))
    return Fraction(total, comb(n, k)*factorial(k)*norm)


def joint_floor(n, d, b):
    return Fraction(1, 2) + (Fraction(n*n, d) - sum(x*x for x in packed(n, b))) / (2*n*(n-1))


def independent_pair_average(blocks):
    # A same-block pair has swap expectation -1. Distinct blocks contribute
    # the overlap of their uniform one-particle reduced density matrices.
    swap_sum = Fraction(0)
    slots = [(j, s) for j, block in enumerate(blocks) for s in block]
    for (i, _), (j, _) in combinations(slots, 2):
        if i == j:
            swap_sum -= 1
        else:
            swap_sum += Fraction(len(set(blocks[i]) & set(blocks[j])),
                                 len(blocks[i])*len(blocks[j]))
    return (1 + swap_sum / comb(len(slots), 2)) / 2


def inv(z):
    norm = z.re*z.re + z.im*z.im
    return Gaussian(Fraction(z.re, norm), Fraction(-z.im, norm))


def extraction_from_physical_phases(state, n, slots, x):
    k = len(slots)
    scale = Gaussian(Fraction(1, 2*k))
    # z(t) lies exactly on the unit circle over Q(i), and all 2k+1 points
    # are distinct. The constant coefficient of z^k P(C(z)) isolates per(X).
    phases = [Gaussian(Fraction(1-t*t, 1+t*t), Fraction(2*t, 1+t*t))
              for t in range(2*k+1)]
    reconstructed = ZERO
    for j, z in enumerate(phases):
        c = eye(n)
        for i, r in enumerate(slots):
            for l, s in enumerate(slots):
                c[r][s] = (Gaussian(x[i][l]) + z) * scale
        value = optical_polynomial(state, c, [[v.conj() for v in row] for row in c])
        lagrange = ONE
        for h, w in enumerate(phases):
            if h != j:
                lagrange *= (-w) * inv(z + (-w))
        reconstructed += value * prod([z]*k, start=ONE) * lagrange
    return reconstructed * (2*k)**(2*k)


def main():
    floor_cases = partition_cases = 0
    for n in range(1, 17):
        for b in range(1, n+1):
            for sizes in partitions(n, b):
                coeff = transversal_counts(sizes) + [0]*n
                for k in range(n+1):
                    lower = predicted_transversals(n, b, k)
                    assert coeff[k] >= lower
                    if sizes == packed(n, b):
                        assert coeff[k] == lower
                partition_cases += 1
    for n in range(1, 7):
        for b in range(1, min(3, n)+1):
            # All blocks occupy mutually orthogonal label spaces.
            state = wedges(label_blocks(n, b, n))
            for k in range(n+1):
                expected = Fraction(predicted_transversals(n, b, k),
                                    factorial(k)*comb(n, k))
                assert physical_average(state, n, k) == expected
                floor_cases += 1
    pair_cases = explicit_pairs = 0
    for n in range(2, 31):
        for d in range(1, n+1):
            if n % d:
                continue
            for b in range(1, d+1):
                blocks = label_blocks(n, b, d)
                expected = joint_floor(n, d, b)
                assert independent_pair_average(blocks) == expected
                pair_cases += 1
                if n <= 6:
                    assert physical_average(wedges(blocks), n, 2) == expected
                    explicit_pairs += 1

    # Gaussian-integer internal state gives nonreal three-cycle coefficients.
    state = {(0, 0, 1): Gaussian(1, 2), (0, 1, 0): Gaussian(-1, 1),
             (1, 0, 0): Gaussian(3), (1, 1, 0): Gaussian(2, -1)}
    phase_cases = [
        (state, 3, (0, 2), [[1, 1], [1, 1]]),
        (state, 3, (0, 1, 2), [[1, 1, 0], [0, 1, 1], [1, 0, 1]]),
        (state, 3, (0, 1, 2), [[1, 1, 0], [1, 1, 0], [1, 1, 0]]),
        (antisymmetric(3), 3, (0, 1), [[1, 0], [0, 1]]),
    ]
    for s, n, slots, x in phase_cases:
        value = extraction_from_physical_phases(s, n, slots, x)
        assert value == weight_numerator(s, n, slots)*permanent(x)

    print(f"Depth floor: {partition_cases} block partitions checked through n=16; "
          f"{floor_cases} exact wedge-state marginal averages through n=6.")
    print(f"Joint two-slot floor: {pair_cases} cyclic label packings through n=30; "
          f"{explicit_pairs} also checked by explicit state vectors.")
    print(f"Physical phase extraction: {len(phase_cases)} exact rational-circle interpolations.")


if __name__ == "__main__":
    main()
