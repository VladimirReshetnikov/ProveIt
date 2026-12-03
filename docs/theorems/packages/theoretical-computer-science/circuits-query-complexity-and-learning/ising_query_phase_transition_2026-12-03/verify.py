#!/usr/bin/env python3
"""Exact finite checks accompanying paper.tex. No third-party dependencies.

These are regression checks of finite identities and estimates, NOT a
formal proof of the infinite-volume theorems.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import product
from random import Random


def sphere_size(b, r):
    return 1 if r == 0 else (b + 1) * b ** (r - 1)


def two_center_count(b, k, i, j):
    if j == 0:
        return 1
    return b ** j if i in (0, k) else (b - 1) * b ** (j - 1)


def check_geometry():
    checks = 0
    for b in range(2, 6):
        for k in range(1, 7):
            depth = 3
            adj = [[] for _ in range(k + 1)]

            def edge(u, v):
                adj[u].append(v)
                adj[v].append(u)

            def grow(u, count, left):
                if not left:
                    return
                for _ in range(count):
                    v = len(adj)
                    adj.append([])
                    edge(u, v)
                    grow(v, b, left - 1)

            for i in range(k):
                edge(i, i + 1)
            for i in range(k + 1):
                grow(i, b if i in (0, k) else b - 1, depth)

            def distances(start):
                dist = {start: 0}
                todo = deque([start])
                while todo:
                    u = todo.popleft()
                    for v in adj[u]:
                        if v not in dist:
                            dist[v] = dist[u] + 1
                            todo.append(v)
                return dist

            a, c = distances(0), distances(k)
            actual = Counter((a[v], c[v]) for v in range(len(adj)))
            predicted = Counter()
            for i in range(k + 1):
                for j in range(depth + 1):
                    predicted[i + j, k - i + j] = two_center_count(b, k, i, j)
            assert actual == predicted
            checks += len(predicted)
    return checks


def make_tree(rng, remaining, depth):
    if depth == 0 or not remaining or rng.randrange(5) == 0:
        return rng.choice((-1, 1))
    i = rng.choice(remaining)
    rest = tuple(j for j in remaining if j != i)
    return (i, make_tree(rng, rest, depth - 1), make_tree(rng, rest, depth - 1))


def run_tree(tree, x):
    inspected = set()
    while not isinstance(tree, int):
        i, zero, one = tree
        assert i not in inspected
        inspected.add(i)
        tree = one if x[i] else zero
    return tree, frozenset(inspected)


def check_resampling():
    # Nonuniform product law P(U_i=1)=1/3. All arithmetic is integer
    # with common denominator 3^5 or its square.
    n = 5
    words = list(product((0, 1), repeat=n))
    weights = [2 ** (n - sum(x)) for x in words]
    denom = 3 ** n
    rng = Random(236)
    trees = [make_tree(rng, tuple(range(n)), rng.randrange(1, n + 1)) for _ in range(14)]
    trees += [(0, -1, 1), (0, (1, -1, 1), (2, -1, 1))]
    outputs = [[run_tree(tree, x) for x in words] for tree in trees]
    means = [sum(w * ans for w, (ans, _) in zip(weights, out)) for out in outputs]
    checked = 0
    for f, out_f in enumerate(outputs):
        for g, out_g in enumerate(outputs):
            e_fg = sum(w * fa * ga for w, (fa, _), (ga, _) in zip(weights, out_f, out_g))
            cov_num = denom * e_fg - means[f] * means[g]
            hybrid_num = overlap_num = 0
            for ix, x in enumerate(words):
                fx, qf = out_f[ix]
                for iy, y in enumerate(words):
                    gy, qg = out_g[iy]
                    mass = weights[ix] * weights[iy]
                    overlap = bool(qf & qg)
                    hybrid = tuple(x[j] if j in qf else y[j] for j in range(n))
                    gh, qh = run_tree(trees[g], hybrid)
                    if not overlap:
                        assert (gh, qh) == (gy, qg)
                    hybrid_num += mass * fx * gh
                    overlap_num += mass * overlap
            assert hybrid_num == denom * e_fg
            assert abs(cov_num) <= 2 * overlap_num
            # Independent marginal inclusion probabilities (same denominator).
            qf_num = [sum(w for w, (_, q) in zip(weights, out_f) if i in q) for i in range(n)]
            qg_num = [sum(w for w, (_, q) in zip(weights, out_g) if i in q) for i in range(n)]
            assert overlap_num <= sum(a * b for a, b in zip(qf_num, qg_num))
            checked += 1
    return checked


def profile(b, n, rng, radius_cap=12):
    # Conditional radial inclusion probabilities for a set of exactly n
    # vertices: choose fixed counts uniformly within each sphere.
    radii = list(range(radius_cap + 1))
    rng.shuffle(radii)
    counts = [0] * (radius_cap + 1)
    left = n
    for r in radii:
        cap = min(left, sphere_size(b, r))
        if cap:
            counts[r] = rng.randrange(cap + 1)
            left -= counts[r]
    for r in reversed(radii):
        extra = min(left, sphere_size(b, r) - counts[r])
        counts[r] += extra
        left -= extra
    assert left == 0 and sum(counts) == n
    return [F(c, sphere_size(b, r)) for r, c in enumerate(counts)]


def expected_overlap(b, k, q, z):
    total = F(0)
    for i in range(k + 1):
        for j in range(min(len(q) - i, len(z) - (k - i))):
            total += two_center_count(b, k, i, j) * q[i + j] * z[k - i + j]
    return total


def check_weighted_sum():
    rng = Random(12203)
    checks = 0
    # Exact rational exponent parameters: B=b^p, D=b^delta.
    for b, B, D in [(4, 2, 2), (16, 2, 4), (16, 8, 2), (16, 4, 4)]:
        K = 1 / (1 - F(1, B)) + (1 / (1 - F(1, B)) + 2 / (1 - F(1, D)) ** 2) ** 2
        for _ in range(40):
            h, l = rng.randrange(4), rng.randrange(4)
            n, m = b ** h, b ** l
            q, z = profile(b, n, rng), profile(b, m, rng)
            # I_k <= min(1, expected overlap); compare even this upper
            # envelope to the size-conditioned bound in Theorem 3.4.
            total = sum(B ** k * min(F(1), expected_overlap(b, k, q, z))
                        for k in range(1, len(q) + len(z) - 1))
            assert total <= K * B ** (h + l), (b, B, n, m, total)
            checks += 1
    return checks


def sphere_saturation_example():
    # Full spheres around the two centers. The probability of overlap is
    # exactly one for even k <= 2R; zero otherwise. The untruncated
    # first-moment overlap bound overcounts by an increasing factor.
    b, B = 4, 2
    rows = []
    for R in (2, 4, 8, 16):
        q = [F(0)] * R + [F(1)]
        unsaturated = sum(B ** k * expected_overlap(b, k, q, q) for k in range(1, 2 * R + 1))
        saturated = sum(B ** k for k in range(2, 2 * R + 1, 2))
        n = sphere_size(b, R)
        assert saturated <= unsaturated
        assert saturated <= F(4, 3) * n
        rows.append((R, n, F(saturated, n), F(unsaturated, n)))
    return rows


def main():
    print('Exact finite regression checks (standard library only)')
    print(f'Two-center sphere counts: {check_geometry()} entries PASS')
    print(f'Independent adaptive decision-tree pairs: {check_resampling()} pairs PASS')
    print(f'Size-conditioned weighted-overlap bounds: {check_weighted_sum()} profiles PASS')
    print('Endpoint saturation illustration (b=4, p=1/2):')
    print('radius | set size | actual weighted sum / size | union-bound sum / size')
    for R, n, actual, union in sphere_saturation_example():
        print(f'{R:6d} | {n:8d} | {str(actual):>26s} | {str(union):>22s}')
    print('All checks passed. These finite checks do not prove infinite-volume assertions.')


if __name__ == '__main__':
    main()
