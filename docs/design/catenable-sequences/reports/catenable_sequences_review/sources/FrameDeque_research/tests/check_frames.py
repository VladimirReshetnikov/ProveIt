#!/usr/bin/env python3
"""Independent finite-frame identity checker over small modular rings.

This validates the optional theorem appendix, not a deque implementation.
Reference summaries enumerate every sequence position. Candidate cache updates
use only the matrix formulas in the appendix, with no variable exponentiation.
"""
import json
import math
import random


def zeros(m, n):
    return tuple((0,) * n for _ in range(m))


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def add(a, b, p):
    return tuple(tuple((x + y) % p for x, y in zip(ar, br))
                 for ar, br in zip(a, b))


def sub(a, b, p):
    return tuple(tuple((x - y) % p for x, y in zip(ar, br))
                 for ar, br in zip(a, b))


def tr(a):
    return tuple(zip(*a))


def mm(a, b, p):
    return tuple(tuple(sum(x * y for x, y in zip(ar, bc)) % p
                       for bc in zip(*b)) for ar in a)


def mv(a, x, p):
    return tuple(sum(y * z for y, z in zip(row, x)) % p for row in a)


def outer(x, y, p):
    return tuple(tuple(a * b % p for b in y) for a in x)


def diag_blocks(a, b):
    return tuple(tuple(row) + (0,) * len(b) for row in a) + \
           tuple((0,) * len(a) + tuple(row) for row in b)


def polynomial_frame(d, p):
    q = d + 1
    t = tuple(tuple(math.comb(j, h) % p if h <= j else 0
                    for h in range(q)) for j in range(q))
    inv = tuple(tuple(((-1) ** (j-h) * math.comb(j, h)) % p if h <= j else 0
                      for h in range(q)) for j in range(q))
    jmat = tuple(tuple((-1) ** i % p if i == j else 0
                       for j in range(q)) for i in range(q))
    return t, inv, jmat, (1,) + (0,) * d


def periodic_frame(h, p):
    t = tuple(tuple(int(i == (j + 1) % h) for j in range(h))
              for i in range(h))
    inv = tuple(tuple(int(i == (j - 1) % h) for j in range(h))
                for i in range(h))
    jmat = tuple(tuple(int(i == (-j) % h) for j in range(h))
                 for i in range(h))
    return t, inv, jmat, (1,) + (0,) * (h - 1)


def combined_frame(d, h, p):
    f, g = polynomial_frame(d, p), periodic_frame(h, p)
    return tuple(diag_blocks(f[i], g[i]) for i in range(3)) + (f[3] + g[3],)


def frame_values(frame, n, p):
    t, _, _, v = frame
    out = []
    for _ in range(n):
        out.append(v)
        v = mv(t, v, p)
    return out


def reference_summary(xs, r, frame, p):
    t, inv, _, _ = frame
    q = len(t)
    pmat, qmat = eye(q), eye(q)
    gram, moment = zeros(q, q), zeros(r, q)
    for x, v in zip(xs, frame_values(frame, len(xs), p)):
        pmat, qmat = mm(pmat, t, p), mm(inv, qmat, p)
        gram = add(gram, outer(v, v, p), p)
        moment = add(moment, outer(x, v, p), p)
    return len(xs), pmat, qmat, gram, moment


def mirror_matrix(summary, frame, p):
    return mm(mm(summary[1], frame[1], p), frame[2], p)


def transform(tag, xs, frame, p):
    eps, a, b = tag
    source = xs if eps == 1 else list(reversed(xs))
    out = []
    for x, v in zip(source, frame_values(frame, len(xs), p)):
        u, w = mv(a, x, p), mv(b, v, p)
        out.append(tuple((y + z) % p for y, z in zip(u, w)))
    return out


def compose(outer_tag, inner_tag, summary, frame, p):
    eps, a, b = outer_tag
    delta, c, d = inner_tag
    k = eye(len(frame[0])) if eps == 1 else mirror_matrix(summary, frame, p)
    return eps * delta, mm(a, c, p), add(b, mm(mm(a, d, p), k, p), p)


def acted_summary(tag, summary, frame, p):
    eps, a, b = tag
    n, pmat, qmat, g, m = summary
    k = eye(len(frame[0])) if eps == 1 else mirror_matrix(summary, frame, p)
    result_m = add(mm(mm(a, m, p), tr(k), p), mm(b, g, p), p)
    return n, pmat, qmat, g, result_m


def cat_summary(x, y, p):
    n, px, qx, gx, mx = x
    m, py, qy, gy, my = y
    return (n + m, mm(px, py, p), mm(qy, qx, p),
            add(gx, mm(mm(px, gy, p), tr(px), p), p),
            add(mx, mm(my, tr(px), p), p))


def left_residual(z, x, p):
    n, pz, qz, gz, mz = z
    m, px, qx, gx, mx = x
    return (n-m, mm(qx, pz, p), mm(qz, px, p),
            mm(mm(qx, sub(gz, gx, p), p), tr(qx), p),
            mm(sub(mz, mx, p), tr(qx), p))


def right_residual(z, y, p):
    n, pz, qz, gz, mz = z
    m, py, qy, gy, my = y
    px, qx = mm(pz, qy, p), mm(py, qz, p)
    return (n-m, px, qx,
            sub(gz, mm(mm(px, gy, p), tr(px), p), p),
            sub(mz, mm(my, tr(px), p), p))


def main():
    rng = random.Random(20261204)
    moduli = (2, 3, 4, 5, 6, 97)
    counts = dict(frame_relations=0, composition=0, restriction=0,
                  action_summary=0, catenation=0, left_residual=0,
                  right_residual=0, reversal=0)
    for iteration in range(1200):
        p, r = rng.choice(moduli), rng.randint(1, 3)
        d, h = rng.randint(0, 3), rng.randint(1, 4)
        kind = iteration % 3
        frame = (polynomial_frame(d, p) if kind == 0 else
                 periodic_frame(h, p) if kind == 1 else combined_frame(d, h, p))
        t, inv, jmat, v = frame
        q = len(t)
        assert mm(t, inv, p) == mm(inv, t, p) == eye(q)
        assert mm(jmat, jmat, p) == eye(q)
        assert mm(mm(jmat, t, p), jmat, p) == inv
        assert mv(jmat, v, p) == v
        counts['frame_relations'] += 1

        n = rng.randint(0, 18)
        xs = [tuple(rng.randrange(p) for _ in range(r)) for _ in range(n)]
        summary = reference_summary(xs, r, frame, p)

        def random_tag():
            a = tuple(tuple(rng.randrange(p) for _ in range(r))
                      for _ in range(r))
            b = tuple(tuple(rng.randrange(p) for _ in range(q))
                      for _ in range(r))
            if iteration % 10 == 0:
                a = zeros(r, r)
            return rng.choice((-1, 1)), a, b

        tag, inner = random_tag(), random_tag()
        assert transform(compose(tag, inner, summary, frame, p), xs, frame, p) == \
               transform(tag, transform(inner, xs, frame, p), frame, p)
        counts['composition'] += 1

        cuts = sorted((0, n, rng.randint(0, n), rng.randint(0, n)))
        pieces = [xs[a:b] for a, b in zip(cuts, cuts[1:])]
        eps, a, b = tag
        if eps == -1:
            pieces.reverse()
        prefix_p, rebuilt = eye(q), []
        for piece in pieces:
            restricted = eps, a, mm(b, prefix_p, p)
            rebuilt.extend(transform(restricted, piece, frame, p))
            prefix_p = mm(prefix_p, reference_summary(piece, r, frame, p)[1], p)
        assert rebuilt == transform(tag, xs, frame, p)
        counts['restriction'] += 1

        assert acted_summary(tag, summary, frame, p) == \
               reference_summary(transform(tag, xs, frame, p), r, frame, p)
        counts['action_summary'] += 1
        cut = rng.randint(0, n)
        left = reference_summary(xs[:cut], r, frame, p)
        right = reference_summary(xs[cut:], r, frame, p)
        assert cat_summary(left, right, p) == summary
        counts['catenation'] += 1
        assert left_residual(summary, left, p) == right
        counts['left_residual'] += 1
        assert right_residual(summary, right, p) == left
        counts['right_residual'] += 1
        assert acted_summary((-1, eye(r), zeros(r, q)), summary, frame, p) == \
               reference_summary(list(reversed(xs)), r, frame, p)
        counts['reversal'] += 1
    print(json.dumps({'seed': 20261204, 'moduli': moduli,
                      'frame_families': ['polynomial', 'periodic', 'direct_sum'],
                      'checks': counts, 'total': sum(counts.values()),
                      'status': 'PASS'}, indent=2))


if __name__ == '__main__':
    main()
