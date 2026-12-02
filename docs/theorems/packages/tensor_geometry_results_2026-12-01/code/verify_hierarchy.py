#!/usr/bin/env python3
"""Finite, reproducible checks for the coarsening-hierarchy construction.

Only Python's standard library is required. All matching choices minimize
integer squared distances using the Hungarian algorithm with integer duals.
The checks validate finite combinatorial constructions; they do not prove
the imported Euclidean-price theorem or replace the manuscript's proof.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import random
from collections import Counter
from pathlib import Path


def assignment(cost: list[list[int]]) -> list[int]:
    """Exact Hungarian assignment for a square integer cost matrix."""
    n = len(cost)
    assert all(len(row) == n for row in cost)
    if not n:
        return []
    u, v, p, way = ([0] * (n + 1) for _ in range(4))
    big = max(map(max, cost), default=0) * (n + 1) + 1
    for i in range(1, n + 1):
        p[0] = i
        j0 = 0
        minimum = [big] * (n + 1)
        used = [False] * (n + 1)
        while True:
            used[j0] = True
            i0 = p[j0]
            delta, j1 = big, 0
            for j in range(1, n + 1):
                if not used[j]:
                    reduced = cost[i0 - 1][j - 1] - u[i0] - v[j]
                    if reduced < minimum[j]:
                        minimum[j], way[j] = reduced, j0
                    if minimum[j] < delta:
                        delta, j1 = minimum[j], j
            for j in range(n + 1):
                if used[j]:
                    u[p[j]] += delta
                    v[j] -= delta
                else:
                    minimum[j] -= delta
            j0 = j1
            if p[j0] == 0:
                break
        while True:
            j1 = way[j0]
            p[j0] = p[j1]
            j0 = j1
            if j0 == 0:
                break
    answer = [0] * n
    for j in range(1, n + 1):
        answer[p[j] - 1] = j - 1
    assert len(set(answer)) == n
    primal = sum(cost[i][answer[i]] for i in range(n))
    assert primal == -v[0]
    assert all(cost[i][j] >= u[i + 1] + v[j + 1]
               for i in range(n) for j in range(n))
    return answer


def grid(d: int, k: int):
    assert d >= 1 and k >= 2 and k % 2 == 0
    points = list(itertools.product(range(k), repeat=d))
    position = {x: i for i, x in enumerate(points)}
    antipode = [position[tuple(k - 1 - z for z in x)] for x in points]
    target = [(i, j) for i, j in enumerate(antipode) if i < j]
    return points, position, antipode, target


def group_counts(edges, colors):
    return Counter(tuple(sorted((colors[i], colors[j]))) for i, j in edges)


def square_distance(points, i, j):
    return sum((a - b) ** 2 for a, b in zip(points[i], points[j]))


def construct_matching(points, target, colors):
    groups = {c: [] for c in sorted(set(colors))}
    for i, c in enumerate(colors):
        groups[c].append(i)
    offsets = {c: 0 for c in groups}
    counts = group_counts(target, colors)
    result = []

    def reserve(c, count):
        start = offsets[c]
        offsets[c] += count
        chunk = groups[c][start:offsets[c]]
        assert len(chunk) == count
        return chunk

    for (a, b), count in sorted(counts.items()):
        left = reserve(a, count)
        right = reserve(b, count)
        costs = [[square_distance(points, i, j) for j in right] for i in left]
        permutation = assignment(costs)
        result.extend((left[i], right[j]) for i, j in enumerate(permutation))
    assert all(offsets[c] == len(groups[c]) for c in groups)
    return result


def validate_matching(points, target, colors, edges, d, k, r):
    n = len(points)
    incidences = sorted(i for edge in edges for i in edge)
    assert incidences == list(range(n))
    assert group_counts(edges, colors) == group_counts(target, colors)
    mean = sum(math.sqrt(square_distance(points, i, j)) / k
               for i, j in edges) / (n / 2)
    bound = math.sqrt(2 * math.log(r * (r + 1))) + math.sqrt(d) / k
    assert mean <= bound + 1e-12
    # Check the sharper type-entropy bound before maximizing entropy.
    sizes = group_counts(target, colors).values()
    entropy_bound = sum((m / (n / 2)) * math.sqrt(2 * math.log(n / m))
                        for m in sizes) + math.sqrt(d) / k
    assert mean <= entropy_bound + 1e-12
    return mean, bound


def route_check(d, k):
    points, position, antipode, target = grid(d, k)
    n = len(points)

    def a(x):
        return x + 1 if x % 2 == 0 else x - 1

    def b(x):
        if x in (0, k - 1):
            return x
        return x + 1 if x % 2 else x - 1

    perm_a = [position[tuple(a(x) for x in p)] for p in points]
    perm_b = [position[tuple(b(x) for x in p)] for p in points]
    assert all(perm_a[perm_a[i]] == i and perm_a[i] != i for i in range(n))
    assert all(perm_b[perm_b[i]] == i for i in range(n))
    completed_b = perm_b.copy()
    for i, point in enumerate(points):
        if perm_b[i] == i:
            other = (k - 1 - point[0],) + point[1:]
            completed_b[i] = position[other]
    assert all(completed_b[completed_b[i]] == i and completed_b[i] != i
               for i in range(n))

    for perm in (perm_a, completed_b):
        longest = max(math.sqrt(square_distance(points, i, perm[i])) / k
                      for i in range(n))
        assert longest <= max(1, math.sqrt(d) / k) + 1e-12

    # Check the full reversal permutation, not just selected trajectories.
    all_positions = list(range(n))
    for stage in range(k):
        perm = perm_a if stage % 2 == 0 else perm_b
        all_positions = [perm[x] for x in all_positions]
    assert all_positions == antipode

    starts = [i for i, _ in target]
    positions = starts.copy()
    congestion = 0
    for stage in range(k):
        assert len(set(positions)) == len(positions)
        perm = perm_a if stage % 2 == 0 else perm_b
        traversals = Counter(tuple(sorted((x, perm[x]))) for x in positions
                             if x != perm[x])
        congestion = max(congestion, max(traversals.values(), default=0))
        assert max(traversals.values(), default=0) <= 2
        positions = [perm[x] for x in positions]
    assert positions == [antipode[x] for x in starts]
    return {"d": d, "k": k, "parties": n, "source_copies": 2 * k,
            "maximum_congestion": congestion, "reversal_verified": True}


def run_checks():
    rng = random.Random(20261201)
    assignments_checked = 0
    for n in range(1, 7):
        for _ in range(8):
            cost = [[rng.randrange(30) for _ in range(n)] for _ in range(n)]
            ans = assignment(cost)
            optimum = min(sum(cost[i][p[i]] for i in range(n))
                          for p in itertools.permutations(range(n)))
            assert sum(cost[i][ans[i]] for i in range(n)) == optimum
            assignments_checked += 1

    families = []
    # All colorings on the small grids, followed by structured and random
    # tests at larger sizes. Enumeration is labelled, so it includes every
    # partition into at most r blocks, with harmless repetitions.
    for d, k, r, exhaustive in [(2, 2, 4, True), (3, 2, 3, True),
                                (2, 4, 4, False), (3, 4, 5, False),
                                (2, 6, 6, False)]:
        points, _, _, target = grid(d, k)
        n = len(points)
        if exhaustive:
            colorings = itertools.product(range(r), repeat=n)
        else:
            deterministic = [tuple(0 for _ in points),
                             tuple(i % r for i in range(n)),
                             tuple(sum(p) % r for p in points),
                             tuple(min(r - 1, p[0] * r // k) for p in points)]
            colorings = itertools.chain(deterministic,
                (tuple(rng.randrange(r) for _ in points) for _ in range(160)))
        count, max_mean, bound = 0, 0.0, 0.0
        for colors in colorings:
            edges = construct_matching(points, target, colors)
            mean, bound = validate_matching(points, target, colors, edges, d, k, r)
            max_mean = max(max_mean, mean)
            count += 1
        families.append({"d": d, "k": k, "r": r, "parties": n,
                         "colorings_checked": count, "exhaustive": exhaustive,
                         "maximum_observed_mean_length": max_mean,
                         "proved_uniform_bound": bound,
                         "all_group_multiplicities_preserved": True})

    routes = [route_check(d, k) for d, k in
              [(1, 2), (1, 4), (1, 6), (2, 2), (2, 4), (2, 6),
               (3, 2), (3, 4), (4, 2), (4, 4)]]

    constants = []
    for r in [2, 3, 4, 10, 100, 1000]:
        t = math.log(r + 1)
        for d in [max(2, math.ceil(t)), max(10, math.ceil(t)), 100, 1000]:
            z = math.sqrt(d / t)
            k = 2 * math.ceil(z / 2)
            c = math.sqrt(2 * math.log(r * (r + 1))) + math.sqrt(d) / k
            assert k >= z and k <= 3 * z
            assert c <= 3 * math.sqrt(t) + 1e-12
            assert c + 2 <= 5 * math.sqrt(t)
            assert math.sqrt(d) / (4 * (c + 2)) >= z / 20 - 1e-12
            constants.append({"d": d, "r": r, "k": k,
                              "lower_cost_bound": z / 20,
                              "upper_cost_bound": 2 * k})

    return {"status": "PASS", "seed": 20261201,
            "integer_assignment_optimality_checks": assignments_checked,
            "matching_families": families, "routing": routes,
            "parameter_constant_checks": constants,
            "scope": "Finite combinatorial and numerical checks; the analytic proof and imported spectral theorem are not replaced by tests."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1] /
                                "verification" / "hierarchy.json")
    args = parser.parse_args()
    report = run_checks()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"],
                      "group_colorings": sum(x["colorings_checked"] for x in report["matching_families"]),
                      "routing_cases": len(report["routing"]),
                      "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
