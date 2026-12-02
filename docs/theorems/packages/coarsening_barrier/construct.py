#!/usr/bin/env python3
"""Exact finite matching construction for the coarsening-barrier paper.

Vertices are indexed in lexicographic order by integer tuples in range(k)^d.
The actual Euclidean positions are (index+1/2)/k in each coordinate.
All assignment costs are squared distances in integer grid units, so no
floating-point arithmetic is used in the construction.  No tensor coefficient
arrays are materialized.  A lazy family iterator is provided for small inputs;
for large inputs the family is an exponentially large implicit specification.
"""
from collections import defaultdict, Counter
from itertools import product
import argparse
import json
import sys


def grid(d, k):
    if d < 1 or k < 2 or k % 2:
        raise ValueError("require d >= 1 and even k >= 2")
    return tuple(product(range(k), repeat=d))


def edge(a, b):
    if a == b:
        raise ValueError("loops are not matching edges")
    return (a, b) if a < b else (b, a)


def normalize(edges):
    return tuple(sorted(edge(a, b) for a, b in edges))


def perfect(M, n):
    return len(M) * 2 == n and sorted(x for e in M for x in e) == list(range(n))


def antipodal(vertices, k):
    ids = {x: i for i, x in enumerate(vertices)}
    return normalize((i, j) for i, x in enumerate(vertices)
                     for j in [ids[tuple(k - 1 - a for a in x)]] if i < j)


def sqdist(x, y):
    return sum((a - b)**2 for a, b in zip(x, y))


def signature(M, colors):
    return Counter(tuple(sorted((colors[a], colors[b]))) for a, b in M)


def hungarian(cost):
    """Minimize a square integer cost matrix; return row-to-column permutation.

    O(n^3) shortest augmenting path algorithm with integral potentials.
    Strict comparisons and ascending scans provide deterministic tie handling.
    """
    n = len(cost)
    if any(len(row) != n for row in cost):
        raise ValueError("cost must be square")
    if not n:
        return []
    u, v, p, way = ([0] * (n + 1) for _ in range(4))
    for i in range(1, n + 1):
        p[0] = i
        j0 = 0
        minv = [None] * (n + 1)
        used = [False] * (n + 1)
        while True:
            used[j0] = True
            i0 = p[j0]
            delta, j1 = None, 0
            for j in range(1, n + 1):
                if used[j]:
                    continue
                cur = cost[i0 - 1][j - 1] - u[i0] - v[j]
                if minv[j] is None or cur < minv[j]:
                    minv[j] = cur
                    way[j] = j0
                if delta is None or minv[j] < delta:
                    delta, j1 = minv[j], j
            if delta is None:
                raise AssertionError("augmenting path must exist")
            for j in range(n + 1):
                if used[j]:
                    u[p[j]] += delta
                    v[j] -= delta
                elif j:
                    minv[j] -= delta
            j0 = j1
            if p[j0] == 0:
                break
        while j0:
            j1 = way[j0]
            p[j0] = p[j1]
            j0 = j1
    assignment = [-1] * n
    for j in range(1, n + 1):
        assignment[p[j] - 1] = j - 1
    assert sorted(assignment) == list(range(n))
    assert sum(cost[i][j] for i, j in enumerate(assignment)) == -v[0]
    return assignment


def pair_sets(vertices, left, right):
    left, right = sorted(left), sorted(right)
    if len(left) != len(right) or set(left) & set(right):
        raise ValueError("disjoint equal-sized endpoint sets required")
    costs = [[sqdist(vertices[a], vertices[b]) for b in right] for a in left]
    return [edge(left[i], right[j]) for i, j in enumerate(hungarian(costs))]


def lift_matching(vertices, target, colors):
    """Proposition 3.4: a branch with exactly the target quotient signature."""
    n = len(vertices)
    if len(colors) != n or not perfect(target, n):
        raise ValueError("invalid coloring or target")
    types = defaultdict(lambda: ([], []))
    for a, b in target:
        if (colors[a], a) > (colors[b], b):
            a, b = b, a
        left, right = types[colors[a], colors[b]]
        left.append(a)
        right.append(b)
    M = normalize(e for key in sorted(types)
                  for e in pair_sets(vertices, *types[key]))
    assert perfect(M, n)
    assert signature(M, colors) == signature(target, colors)
    return M


def compatible_branch(vertices, colors):
    """Interclass matching for a balanced partition with two or three parts."""
    groups = defaultdict(list)
    for i, a in enumerate(colors):
        groups[a].append(i)
    groups = [groups[a] for a in sorted(groups)]
    n, h = len(vertices), len(vertices) // 2
    if len(colors) != n or len(groups) not in (2, 3) or any(len(g) > h for g in groups):
        raise ValueError("need 2 or 3 classes of size at most N/2")
    if len(groups) == 2:
        M = normalize(pair_sets(vertices, *groups))
    else:
        m = {(i, j): len(groups[i]) + len(groups[j]) - h
             for i in range(3) for j in range(i + 1, 3)}
        offsets = [0, 0, 0]
        edges = []
        for (i, j), count in sorted(m.items()):
            assert count >= 0
            left = groups[i][offsets[i]:offsets[i] + count]
            right = groups[j][offsets[j]:offsets[j] + count]
            offsets[i] += count
            offsets[j] += count
            edges.extend(pair_sets(vertices, left, right))
        assert offsets == [len(g) for g in groups]
        M = normalize(edges)
    assert perfect(M, n) and all(colors[a] != colors[b] for a, b in M)
    return M


def stage_permutation(vertices, k, odd_stage):
    ids = {x: i for i, x in enumerate(vertices)}
    def step(a):
        if odd_stage:
            return a ^ 1
        if a in (0, k - 1):
            return a
        return a + 1 if a % 2 else a - 1
    return tuple(ids[tuple(step(a) for a in x)] for x in vertices)


def routing_branches(vertices, k):
    ids = {x: i for i, x in enumerate(vertices)}
    branches = []
    for odd in (True, False):
        perm = stage_permutation(vertices, k, odd)
        edges = [(i, j) for i, j in enumerate(perm) if i < j]
        if not odd:
            for i, j in enumerate(perm):
                if i == j:
                    x = vertices[i]
                    y = (k - 1 - x[0],) + x[1:]
                    j2 = ids[y]
                    if i < j2:
                        edges.append((i, j2))
        M = normalize(edges)
        assert perfect(M, len(vertices))
        branches.append(M)
    return tuple(branches)


def block_sign_colors(vertices, k, b):
    d = len(vertices[0])
    if not 1 <= b <= d:
        raise ValueError("require 1 <= b <= d")
    s = d // b
    s -= (s % 2 == 0)
    colors = []
    for x in vertices:
        color = 0
        for j in range(b):
            signed_sum = sum(2 * x[i] + 1 - k for i in range(j*s, (j+1)*s))
            assert signed_sum != 0
            color = (color << 1) | int(signed_sum > 0)
        colors.append(color)
    return tuple(colors)


def family(vertices, k, r, include_routing=False):
    """Lazy family, with duplicates; exponentially many branches in general.

    include_routing=True is for the fine-grid parameter regime in the paper;
    outside that regime the added routing branches may violate B0.
    """
    n = len(vertices)
    target = antipodal(vertices, k)
    for colors in product(range(r), repeat=n):
        yield "quotient", lift_matching(vertices, target, colors)
    for colors in product(range(3), repeat=n):
        counts = Counter(colors)
        if len(counts) in (2, 3) and max(counts.values()) <= n // 2:
            yield "compatible", compatible_branch(vertices, colors)
    if include_routing:
        for M in routing_branches(vertices, k):
            yield "routing", M


def output_record(vertices, M, kind, colors=None):
    record = {"kind": kind, "matching": M,
              "sum_squared_distance_in_grid_units": sum(sqdist(vertices[a], vertices[b]) for a, b in M)}
    if colors is not None:
        record["quotient_signature"] = [[list(key), value] for key, value in sorted(signature(M, colors).items())]
    return record


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--d", type=int, default=3)
    p.add_argument("--k", type=int, default=2)
    p.add_argument("--r", type=int, default=3)
    p.add_argument("--colors", help="comma-separated integer colors in lexicographic vertex order")
    p.add_argument("--family", action="store_true", help="stream the full family (very expensive)")
    p.add_argument("--limit", type=int, default=10, help="maximum number of streamed branches; 0 for unlimited")
    p.add_argument("--routing", action="store_true", help="include routing branches in the fine-grid regime")
    args = p.parse_args()
    if args.r < 2 or args.limit < 0:
        p.error("require r >= 2 and limit >= 0")
    X = grid(args.d, args.k)
    target = antipodal(X, args.k)
    if args.family:
        from itertools import islice
        print(json.dumps({"d": args.d, "k": args.k, "r": args.r, "vertices": X, "target": target}))
        branches = family(X, args.k, args.r, args.routing)
        if args.limit:
            branches = islice(branches, args.limit)
        for kind, M in branches:
            print(json.dumps(output_record(X, M, kind)))
        return
    if args.colors:
        colors = tuple(map(int, args.colors.split(",")))
        if len(colors) != len(X) or len(set(colors)) > args.r:
            p.error("coloring must contain N entries and at most r distinct labels")
    else:
        colors = block_sign_colors(X, args.k, min(args.d, args.r.bit_length() - 1))
    M = lift_matching(X, target, colors)
    print(json.dumps({"d": args.d, "k": args.k, "r": args.r, "vertices": X, "colors": colors,
                      "target": output_record(X, target, "target", colors),
                      "lift": output_record(X, M, "quotient", colors)}, indent=2))


if __name__ == "__main__":
    main()
