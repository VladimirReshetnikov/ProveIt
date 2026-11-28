#!/usr/bin/env python3
"""Exact finite Heisenberg tests. A present coefficient stores its exponent
of exp(2 pi i / p); its common positive modulus is p^(-h/2). None means zero.
The first calculation uses an explicit Fourier matrix. The second uses only
the predicted coset and the normalized Weyl multiplication law."""
from itertools import product
from fractions import Fraction
import json


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def run(p, d, h):
    vectors = list(product(range(p), repeat=d))
    plane = list(product(vectors, repeat=2))
    half = pow(2, -1, p)
    left = tuple(tuple((2 + i + j + int(i == j)) % p for j in range(d)) for i in range(d))
    right = tuple(tuple((1 + i + j + 2 * int(i == j)) % p for j in range(d)) for i in range(d))
    shift = 1

    def apply(m, x):
        return tuple(dot(row, x) % p for row in m)

    def add(x, y):
        return tuple((i + j) % p for i, j in zip(x, y))

    def sub(x, y):
        return tuple((i - j) % p for i, j in zip(x, y))

    def g(a):
        x, z = a
        w = add(z, apply(right, x))
        xx = tuple((-w[j] % p) if j < h else x[j] for j in range(d))
        zz = x[:h] + w[h:]
        return xx, add(zz, apply(left, xx))

    def cocycle(a, b):
        return half * (dot(a[1], b[0]) - dot(b[1], a[0]))

    zero = (0,) * d
    # Deliberately choose nonzero tail representatives where possible.
    reps = [g((zero, v + (1,) * (d - h))) for v in product(range(p), repeat=h)]
    assert len(set(r[0] for r in reps)) == p ** h
    by_position = {r[0]: r for r in reps}
    assert len(reps) * Fraction(1, p ** h) == 1

    present = absent = 0
    for a in plane:
        x, z = a
        t = g(a)
        for b in plane:
            y, w = b
            direct = None
            if y[h:] == x[h:]:
                direct = (shift + half * (dot(z, x) - dot(w, y)
                          + dot(apply(right, x), x) + dot(apply(left, y), y))
                          + dot(x[:h], y[:h])) % p
            r = by_position.get(sub(y, t[0]))
            predicted = None
            if r is not None:
                s = (add(t[0], r[0]), add(t[1], r[1]))
                ell = (sub(b[0], s[0]), sub(b[1], s[1]))
                assert ell[0] == zero
                predicted = (shift + cocycle(t, r) + cocycle(s, ell)) % p
            assert predicted == direct, (p, d, h, a, b, direct, predicted)
            if direct is None:
                absent += 1
            else:
                present += 1
    return dict(p=p, dimension=d, transformed_coordinates=h, index=len(reps),
                present=present, absent=absent, tested=present + absent)


if __name__ == '__main__':
    results = [run(p, d, h) for p, d in [(5, 1), (7, 1), (3, 2), (5, 2)] for h in range(d + 1)]
    print(json.dumps(dict(cases=results, all_entries=sum(r['tested'] for r in results)), indent=2))
