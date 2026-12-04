#!/usr/bin/env python3
"""Deterministic checks of the positional-action identities over small rings.

The oracle explicitly transforms finite lists. It does not use a deque core.
This checks the algebra, not the data structure's complexity theorem.
"""
import json
import math
import random


def matmul(a, b, p):
    r = len(a)
    return tuple(tuple(sum(a[i][h] * b[h][j] for h in range(r)) % p
                       for j in range(r)) for i in range(r))


def matvec(a, x, p):
    return tuple(sum(row[h] * x[h] for h in range(len(x))) % p
                 for row in a)


def add(x, y, p):
    return tuple((a + b) % p for a, b in zip(x, y))


def scale(a, x, p):
    return tuple(a * v % p for v in x)


def affine_substitute(q, s, t, p):
    """Coefficient vectors of q(s*X+t), including trailing zeros."""
    d, r = len(q) - 1, len(q[0])
    out = []
    for j in range(d + 1):
        v = (0,) * r
        for h in range(j, d + 1):
            v = add(v, scale(math.comb(h, j) * s ** j * t ** (h-j),
                             q[h], p), p)
        out.append(v)
    return tuple(out)


def evaluate(q, i, p):
    v = (0,) * len(q[0])
    for h, a in enumerate(q):
        v = add(v, scale(i ** h, a, p), p)
    return v


def transform(tag, xs, p):
    eps, a, q = tag
    ys = xs if eps == 1 else list(reversed(xs))
    return [add(matvec(a, x, p), evaluate(q, i, p), p)
            for i, x in enumerate(ys)]


def compose(t, u, n, p):
    eps, a, q = t
    delta, b, z = u
    z = affine_substitute(z, eps, 0 if eps == 1 else n - 1, p)
    return (eps * delta, matmul(a, b, p),
            tuple(add(x, matvec(a, y, p), p) for x, y in zip(q, z)))


def moments(xs, k, r, p):
    out = []
    for j in range(k + 1):
        v = (0,) * r
        for i, x in enumerate(xs):
            v = add(v, scale(i ** j, x, p), p)
        out.append(v)
    return tuple(out)


def shift_moments(ms, shift, p):
    r = len(ms[0])
    out = []
    for j in range(len(ms)):
        v = (0,) * r
        for h in range(j + 1):
            v = add(v, scale(math.comb(j, h) * shift ** (j - h),
                             ms[h], p), p)
        out.append(v)
    return tuple(out)


def transformed_moments(tag, ms, n, k, p):
    eps, a, q = tag
    c = 0 if eps == 1 else n - 1
    r, d = len(a), len(q) - 1
    gs = [sum(i ** j for i in range(n)) % p for j in range(k + d + 1)]
    out = []
    for j in range(k + 1):
        v = (0,) * r
        for h in range(j + 1):
            v = add(v, scale(math.comb(j, h) * c ** (j-h) * eps ** h,
                             ms[h], p), p)
        v = matvec(a, v, p)
        for h in range(d + 1):
            v = add(v, scale(gs[j + h], q[h], p), p)
        out.append(v)
    return tuple(out)


def main():
    rng = random.Random(20261203)
    counts = dict(composition=0, restriction=0, moments=0,
                  catenation=0, left_residual=0, right_residual=0)
    # Includes nonfields Z/4Z, Z/6Z, and very small characteristic.
    moduli = (2, 3, 4, 5, 6, 97)
    for _ in range(5000):
        p = rng.choice(moduli)
        r, d, k = rng.randint(1, 3), rng.randint(0, 4), rng.randint(0, 4)
        n = rng.randint(0, 25)
        xs = [tuple(rng.randrange(p) for _ in range(r)) for _ in range(n)]

        def random_tag():
            a = tuple(tuple(rng.randrange(p) for _ in range(r))
                      for _ in range(r))
            q = tuple(tuple(rng.randrange(p) for _ in range(r))
                      for _ in range(d + 1))
            return rng.choice((-1, 1)), a, q

        t, u = random_tag(), random_tag()
        assert transform(compose(t, u, n, p), xs, p) == transform(t, transform(u, xs, p), p)
        counts['composition'] += 1

        cuts = sorted((0, n, rng.randint(0, n), rng.randint(0, n)))
        pieces = []
        eps, a, q = t
        for start, end in zip(cuts, cuts[1:]):
            offset = start if eps == 1 else n - end
            local = (eps, a, affine_substitute(q, 1, offset, p))
            pieces.append(transform(local, xs[start:end], p))
        if eps == -1:
            pieces.reverse()
        assert sum(pieces, []) == transform(t, xs, p)
        counts['restriction'] += 1

        ms = moments(xs, k, r, p)
        assert transformed_moments(t, ms, n, k, p) == moments(transform(t, xs, p), k, r, p)
        counts['moments'] += 1

        cut = rng.randint(0, n)
        left, right = moments(xs[:cut], k, r, p), moments(xs[cut:], k, r, p)
        shifted_right = shift_moments(right, cut, p)
        assert tuple(add(x, y, p) for x, y in zip(left, shifted_right)) == ms
        counts['catenation'] += 1
        delta = tuple(add(x, scale(-1, y, p), p) for x, y in zip(ms, left))
        assert shift_moments(delta, -cut, p) == right
        counts['left_residual'] += 1
        assert tuple(add(x, scale(-1, y, p), p) for x, y in zip(ms, shifted_right)) == left
        counts['right_residual'] += 1
    print(json.dumps({'seed': 20261203, 'moduli': moduli,
                      'checks': counts, 'total': sum(counts.values()),
                      'status': 'PASS'}, indent=2))


if __name__ == '__main__':
    main()
