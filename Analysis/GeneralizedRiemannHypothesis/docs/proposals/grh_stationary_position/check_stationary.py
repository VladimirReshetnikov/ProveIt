#!/usr/bin/env python3
"""Exact rational regression checks for the two-node-set interpolation proof.

The Gram entries use squared row or column scales so that square roots never
enter the arithmetic. Only the finite examples below are verified by this file.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod


def multiply(f, g):
    coeff = [Q(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            coeff[i + j] += a * b
    return tuple(coeff)


def nodal(roots):
    f = (Q(1),)
    for r in roots:
        f = multiply(f, (-r, Q(1)))
    return f


def evaluate(f, z):
    value = Q(0)
    for coefficient in reversed(f):
        value = value * z + coefficient
    return value


def shift(f, power=1):
    return (Q(0),) * power + f


def matrix_rank(row_vectors):
    rows = [list(row) for row in row_vectors]
    pivot = 0
    for column in range(len(rows[0])):
        hit = next((k for k in range(pivot, len(rows)) if rows[k][column]), None)
        if hit is None:
            continue
        rows[pivot], rows[hit] = rows[hit], rows[pivot]
        for k in range(pivot + 1, len(rows)):
            factor = rows[k][column] / rows[pivot][column]
            rows[k] = [a - factor * b for a, b in zip(rows[k], rows[pivot])]
        pivot += 1
    return pivot


def test_nodes(x, y, d, counts):
    L, m = len(x), len(y)
    nodes = x + y
    degree = len(nodes) - 1
    assert L == m + 2*d + 1
    assert all(abs(a - b) >= 1 for a, b in product(nodes, repeat=2) if a != b)
    assert len(set(nodes)) == len(nodes)
    q = nodal(y)
    # The derivative at a simple root is a product omitting this root.
    weights = {a: 1 / prod((a-b for b in nodes if b != a), start=Q(1))
               for a in nodes}
    tx = [(-1)**i * abs(weights[a]) for i, a in enumerate(x)]
    ty = [(-1)**j * abs(weights[b]) for j, b in enumerate(y)]

    def pairing(f, g):
        return sum(w * evaluate(f, a) * evaluate(g, a) for w, a in zip(tx, x))

    def test_pair(f, g):
        fg = multiply(f, g)
        assert len(fg) <= degree + 1
        top = fg[degree] if len(fg) == degree + 1 else Q(0)
        assert sum(weights[a] * evaluate(fg, a) for a in nodes) == top
        expected = (-1)**m * top + sum(
            w * evaluate(f, b) * evaluate(g, b) for w, b in zip(ty, y))
        assert pairing(f, g) == expected
        counts['paired evaluations'] += 1

    chain = [shift(q, a) for a in range(2*d + 1)]
    columns = [nodal(y[:j] + y[j+1:]) for j in range(m)]
    for a, f in enumerate(chain):
        for b, g in enumerate(chain[:2*d + 1-a]):
            test_pair(f, g)
            assert pairing(f, g) == ((-1)**m if a+b == 2*d else 0)
        for g in columns:
            test_pair(f, g)
            assert pairing(f, g) == 0
    assert matrix_rank([[evaluate(f, a) for a in x] for f in chain[:d+1]]) == d+1
    counts['independence checks'] += 1

    scales_sq = [abs(evaluate(nodal(x), b) / evaluate(columns[j], b))
                 for j, b in enumerate(y)]
    for j, f in enumerate(columns):
        q_prime_j = evaluate(f, y[j])
        # The Lagrange section is sqrt(|(pq)'(y_j)|) q_j/q'(y_j).
        # Its squared coefficient agrees with the source's positive scaling.
        assert 1 / (abs(weights[y[j]]) * q_prime_j**2) == scales_sq[j]
        for k, b in enumerate(y):
            cardinal_value = evaluate(f, b) / q_prime_j
            right_entry_sq = cardinal_value**2 * abs(weights[b] / weights[y[j]])
            assert right_entry_sq == (1 if j == k else 0)
            assert cardinal_value >= 0  # sign is retained by the positive square roots
            counts['normalized section entries'] += 1
        for k, g in enumerate(columns):
            for weighted in (False, True):
                h = shift(g) if weighted else g
                test_pair(f, h)
                raw = pairing(f, h)
                if j != k:
                    # Both scales are nonzero, so the scaled entry vanishes.
                    assert raw == 0
                else:
                    expected = (-1)**j * (y[j] if weighted else 1)
                    assert scales_sq[j] * raw == expected
                counts['weighted compression entries' if weighted else 'isometry entries'] += 1

    D = max([Q(1)] + [abs(a) for a in x] + [abs(a-b) for a in x for b in y])
    for i, a in enumerate(x):
        for f in chain:
            assert evaluate(f, a)**2 * abs(weights[a]) <= D**(2*L)
            counts['squared coordinate bounds'] += 1
        for j, f in enumerate(columns):
            assert scales_sq[j] * evaluate(f, a)**2 * abs(weights[a]) <= D**(2*L)
            counts['squared coordinate bounds'] += 1
        for power in range(d):
            assert a * evaluate(chain[power], a) == evaluate(chain[power+1], a)
            counts['shift coordinates'] += 1
    counts['node configurations'] += 1


def main():
    if not __debug__:
        raise SystemExit("Run without -O. The checks use assertions.")
    counts = Counter()
    for m, d in product(range(5), range(4)):
        L = m + 2*d + 1
        for irregular in (False, True):
            if irregular:
                x = tuple(-Q(1 + 4*i + i*i, 2) for i in range(L))
                y = tuple(Q(1 + 3*j + j*j, 2) for j in range(m))
            else:
                x = tuple(Q(-1-i) for i in range(L))
                y = tuple(Q(j) for j in range(m))
            test_nodes(x, y, d, counts)
    for label, count in sorted(counts.items()):
        print(f"{label}: {count}")
    print("All checks passed.")


if __name__ == '__main__':
    main()
