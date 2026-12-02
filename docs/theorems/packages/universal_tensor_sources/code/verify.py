#!/usr/bin/env python3
"""Finite checks for universal tensor sources under coarse grouping.

Standard-library Python only. All matching feasibility, assignment optimality,
factor permutations, and routing checks use exact integers. Square-root/log
cost bounds are diagnostic floating-point checks, not proofs of the theorem.
The full direct-sum tensor and an unknown spectral point are never constructed.
"""

from __future__ import annotations

import itertools
import json
import math
import random
from collections import Counter, defaultdict
from pathlib import Path


SEED = 20261201
STATS = {
    "assignment_problems": 0,
    "assignment_dual_certificates": 0,
    "largest_assignment_order": 0,
    "matching_cases": 0,
    "exact_factor_permutations": 0,
    "binary_tensor_entry_checks": 0,
    "minimum_mean_length_bound_slack": float("inf"),
    "minimum_pair_rms_bound_slack": float("inf"),
    "maximum_mean_length_bound_ratio": 0.0,
}


def squared_distance(a, b):
    return sum((x - y) ** 2 for x, y in zip(a, b))


def canon_edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def canon_matching(edges):
    return tuple(sorted(canon_edge(a, b) for a, b in edges))


def check_matching(matching, n):
    endpoints = [v for edge in matching for v in edge]
    assert len(matching) * 2 == n
    assert sorted(endpoints) == list(range(n))


def hungarian(cost):
    """Minimum assignment with an exact primal/dual optimality certificate."""
    n = len(cost)
    assert all(len(row) == n for row in cost)
    assert all(isinstance(c, int) and c >= 0 for row in cost for c in row)
    if not n:
        return []
    u = [0] * (n + 1)
    v = [0] * (n + 1)
    p = [0] * (n + 1)
    way = [0] * (n + 1)
    inf = (n + 1) * (1 + max(max(row) for row in cost))
    for i in range(1, n + 1):
        p[0] = i
        j0 = 0
        minv = [inf] * (n + 1)
        used = [False] * (n + 1)
        while True:
            used[j0] = True
            i0 = p[j0]
            delta = inf
            j1 = 0
            for j in range(1, n + 1):
                if not used[j]:
                    cur = cost[i0 - 1][j - 1] - u[i0] - v[j]
                    if cur < minv[j]:
                        minv[j] = cur
                        way[j] = j0
                    if minv[j] < delta:
                        delta = minv[j]
                        j1 = j
            assert j1 != 0
            for j in range(n + 1):
                if used[j]:
                    u[p[j]] += delta
                    v[j] -= delta
                else:
                    minv[j] -= delta
            j0 = j1
            if p[j0] == 0:
                break
        while j0:
            j1 = way[j0]
            p[j0] = p[j1]
            j0 = j1
    assignment = [0] * n
    for j in range(1, n + 1):
        assignment[p[j] - 1] = j - 1
    assert sorted(assignment) == list(range(n))
    primal = sum(cost[i][assignment[i]] for i in range(n))
    dual = sum(u[1:]) + sum(v[1:])
    assert primal == dual == -v[0]
    for i in range(n):
        for j in range(n):
            assert u[i + 1] + v[j + 1] <= cost[i][j]
        assert u[i + 1] + v[assignment[i] + 1] == cost[i][assignment[i]]
    STATS["assignment_problems"] += 1
    STATS["assignment_dual_certificates"] += 1
    STATS["largest_assignment_order"] = max(
        STATS["largest_assignment_order"], n
    )
    return assignment


def pair_subsets(vertices, left, right, d, k):
    assert len(left) == len(right)
    assert not (set(left) & set(right))
    if not left:
        return []
    costs = [
        [squared_distance(vertices[a], vertices[b]) for b in right]
        for a in left
    ]
    assignment = hungarian(costs)
    edges = [(left[i], right[j]) for i, j in enumerate(assignment)]
    total_squared = sum(costs[i][j] for i, j in enumerate(assignment))
    rms = math.sqrt(total_squared / len(left)) / k
    bound = math.sqrt(2 * math.log(len(vertices) / len(left))) + math.sqrt(d) / k
    slack = bound - rms
    assert slack >= -1e-11
    STATS["minimum_pair_rms_bound_slack"] = min(
        STATS["minimum_pair_rms_bound_slack"], slack
    )
    return edges


def construct_short_matching(vertices, sigma, tau, r, d, k):
    n = len(vertices)
    assert n % 2 == 0
    assert len(sigma) == len(tau) == n
    assert all(0 <= a < r for a in sigma + tau)
    blocks = defaultdict(list)
    for x, (a, b) in enumerate(zip(sigma, tau)):
        blocks[a, b].append(x)
    edges = []
    for a in range(r):
        diagonal = blocks[a, a]
        assert len(diagonal) % 2 == 0
        half = len(diagonal) // 2
        edges.extend(pair_subsets(vertices, diagonal[:half], diagonal[half:], d, k))
        for b in range(a + 1, r):
            assert len(blocks[a, b]) == len(blocks[b, a])
            edges.extend(pair_subsets(vertices, blocks[a, b], blocks[b, a], d, k))
    matching = canon_matching(edges)
    check_matching(matching, n)
    return matching


def quotient_types(matching, colors):
    return Counter(tuple(sorted((colors[a], colors[b]))) for a, b in matching)


def grouped_factor_permutation(source, target, colors):
    """Map original q-dimensional factors within each merged group."""
    source_types = defaultdict(list)
    target_types = defaultdict(list)
    for edges, buckets in ((source, source_types), (target, target_types)):
        for a, b in edges:
            if (colors[a], a) > (colors[b], b):
                a, b = b, a
            buckets[colors[a], colors[b]].append((a, b))
    assert source_types.keys() == target_types.keys()
    permutation = {}
    for key in sorted(source_types):
        s_edges = sorted(source_types[key])
        t_edges = sorted(target_types[key])
        assert len(s_edges) == len(t_edges)
        for (a, b), (c, e) in zip(s_edges, t_edges):
            permutation[a] = c
            permutation[b] = e
    n = len(colors)
    assert sorted(permutation) == sorted(permutation.values()) == list(range(n))
    assert all(colors[a] == colors[b] for a, b in permutation.items())
    assert canon_matching((permutation[a], permutation[b]) for a, b in source) == target
    STATS["exact_factor_permutations"] += 1
    return permutation


def verify_instance(d, k, r, colors, target, dense_binary=False):
    vertices = list(itertools.product(range(k), repeat=d))
    n = len(vertices)
    check_matching(target, n)
    partner = {}
    for a, b in target:
        partner[a] = b
        partner[b] = a
    tau = tuple(colors[partner[x]] for x in range(n))
    source = construct_short_matching(vertices, tuple(colors), tau, r, d, k)
    assert quotient_types(source, colors) == quotient_types(target, colors)
    permutation = grouped_factor_permutation(source, target, colors)
    if dense_binary:
        for labels in itertools.product((0, 1), repeat=n):
            out_labels = [0] * n
            for a, b in permutation.items():
                out_labels[b] = labels[a]
            source_entry = all(labels[a] == labels[b] for a, b in source)
            target_entry = all(out_labels[a] == out_labels[b] for a, b in target)
            assert source_entry == target_entry
            STATS["binary_tensor_entry_checks"] += 1
    mean_length = sum(
        math.sqrt(squared_distance(vertices[a], vertices[b])) / k for a, b in source
    ) / (n / 2)
    bound = math.sqrt(2 * math.log(r * (r + 1))) + math.sqrt(d) / k
    assert mean_length <= bound + 1e-11
    STATS["minimum_mean_length_bound_slack"] = min(
        STATS["minimum_mean_length_bound_slack"], bound - mean_length
    )
    STATS["maximum_mean_length_bound_ratio"] = max(
        STATS["maximum_mean_length_bound_ratio"], mean_length / bound
    )
    STATS["matching_cases"] += 1
    return source


def all_matchings(vertices):
    if not vertices:
        yield ()
        return
    a = vertices[0]
    for i in range(1, len(vertices)):
        b = vertices[i]
        rest = vertices[1:i] + vertices[i + 1 :]
        for tail in all_matchings(rest):
            yield canon_matching(((a, b),) + tail)


def verify_exhaustive_four_vertices():
    targets = list(all_matchings(tuple(range(4))))
    assert len(targets) == 3
    cases_by_r = {}
    for r in (1, 2, 3):
        count = 0
        for colors in itertools.product(range(r), repeat=4):
            for target in targets:
                verify_instance(2, 2, r, colors, target, dense_binary=True)
                count += 1
        cases_by_r[str(r)] = count
    assert sum(cases_by_r.values()) == 294
    return {"grid": [2, 2], "targets": 3, "cases_by_r": cases_by_r, "cases": 294}


def verify_random_instances():
    rng = random.Random(SEED)
    grids = [(2, 4, 100), (3, 2, 60), (3, 4, 60), (4, 2, 60), (4, 4, 20)]
    result = []
    for d, k, repetitions in grids:
        n = k**d
        vertices = list(itertools.product(range(k), repeat=d))
        for trial in range(repetitions):
            r = (2, 3, 4, 6, 8)[trial % 5]
            shuffled = list(range(n))
            rng.shuffle(shuffled)
            target = canon_matching(zip(shuffled[::2], shuffled[1::2]))
            if trial == 0:
                colors = (0,) * n
            elif trial == 1:
                colors = tuple(int(x[0] >= k // 2) for x in vertices)
            elif trial == 2:
                colors = tuple(sum(x) % r for x in vertices)
            elif trial == 3:
                colors = (0,) * (n - 1) + (1,)
            else:
                colors = tuple(rng.randrange(r) for _ in range(n))
            verify_instance(d, k, r, colors, target)
        result.append({"dimension": d, "side_count": k, "vertices": n, "cases": repetitions})
    return {"seed": SEED, "grids": result, "cases": sum(x[2] for x in grids)}


def coordinate_a(i):
    return i + 1 if i % 2 == 0 else i - 1


def coordinate_b(i, k):
    if i in (0, k - 1):
        return i
    return i + 1 if i % 2 else i - 1


def verify_routing(d, k):
    vertices = list(itertools.product(range(k), repeat=d))
    n = len(vertices)
    index = {x: i for i, x in enumerate(vertices)}
    a = [index[tuple(coordinate_a(i) for i in x)] for x in vertices]
    b = [index[tuple(coordinate_b(i, k) for i in x)] for x in vertices]
    antipode = [index[tuple(k - 1 - i for i in x)] for x in vertices]
    ma = canon_matching((i, a[i]) for i in range(n) if i < a[i])
    mb_edges = [(i, b[i]) for i in range(n) if i < b[i]]
    for i, x in enumerate(vertices):
        if b[i] == i:
            assert all(j in (0, k - 1) for j in x)
            y = (k - 1 - x[0],) + x[1:]
            j = index[y]
            if i < j:
                mb_edges.append((i, j))
    mb = canon_matching(mb_edges)
    check_matching(ma, n)
    check_matching(mb, n)
    for matching in (ma, mb):
        assert all(squared_distance(vertices[x], vertices[y]) <= max(d, k * k) for x, y in matching)
    full_positions = list(range(n))
    for stage in range(k):
        step = a if stage % 2 == 0 else b
        full_positions = [step[x] for x in full_positions]
    assert full_positions == antipode
    starts = [i for i in range(n) if i < antipode[i]]
    positions = list(starts)
    paths = [[x] for x in starts]
    used_resources = set()
    max_congestion = 0
    used_wire_copies = 0
    for stage in range(k):
        assert len(set(positions)) == n // 2
        step = a if stage % 2 == 0 else b
        matching = set(ma if stage % 2 == 0 else mb)
        congestion = Counter()
        new_positions = []
        for path_index, x in enumerate(positions):
            y = step[x]
            new_positions.append(y)
            paths[path_index].append(y)
            if x != y:
                edge = canon_edge(x, y)
                assert edge in matching
                copy = congestion[edge]
                assert copy < 2
                key = (stage, edge, copy)
                assert key not in used_resources
                used_resources.add(key)
                congestion[edge] += 1
                used_wire_copies += 1
        positions = new_positions
        max_congestion = max(max_congestion, max(congestion.values(), default=0))
    assert positions == [antipode[x] for x in starts]
    assert len(used_resources) == used_wire_copies
    assert all(path[0] == x and path[-1] == antipode[x] for x, path in zip(starts, paths))
    return {
        "dimension": d,
        "side_count": k,
        "vertices": n,
        "stages": k,
        "source_copies": 2 * k,
        "target_paths": n // 2,
        "maximum_edge_congestion": max_congestion,
        "used_wire_copies": used_wire_copies,
    }


def verify_parameters():
    cases = []
    for r in (2, 3, 4, 5, 8, 15, 16, 31, 64, 127, 256):
        t = (r - 1).bit_length()
        assert 2 ** (t - 1) < r <= 2**t
        assert r * (r + 1) <= 6**t
        for multiplier in (4, 5, 8, 9, 16, 25, 36):
            d = multiplier * t
            k = 2
            while k * k * t < d:
                k += 2
            assert (k - 2) ** 2 * t < d <= k * k * t
            assert k * k * t <= 4 * d
            assert sum(abs(2 * i + 1 - k) for i in range(k)) * 2 == k * k
            cases.append({"r": r, "t": t, "d": d, "k": k})
    return {
        "cases": len(cases),
        "checks": [
            "t is exactly ceil(log2(r))",
            "r(r+1) <= 6^t",
            "k is the smallest even integer at least sqrt(d/t)",
            "2k <= 4sqrt(d/t)",
            "the exact one-coordinate antipodal absolute mean is 1/2",
        ],
        "sample_cases": cases[:7],
    }


def verify_sharpness_inequalities():
    """Coordinate loss is exact; square-root aggregate bounds are diagnostics."""
    rng = random.Random(SEED + 1)
    random_matchings = 0
    coordinate_checks = 0
    energy_checks = 0
    profile_checks = 0
    equality_checks = 0
    min_scaled_coordinate_slack = None
    min_energy_slack = float("inf")
    min_combined_slack = float("inf")
    min_profile_slack = float("inf")
    for d in (1, 2, 3):
        for k in (2, 4, 6):
            vertices = list(itertools.product(range(k), repeat=d))
            index = {x: i for i, x in enumerate(vertices)}
            n = len(vertices)
            h = n // 2
            for _ in range(12):
                shuffled = list(range(n))
                rng.shuffle(shuffled)
                matching = canon_matching(zip(shuffled[::2], shuffled[1::2]))
                check_matching(matching, n)
                random_matchings += 1
                for j in range(d):
                    cross_count = sum(
                        (vertices[a][j] < k // 2) != (vertices[b][j] < k // 2)
                        for a, b in matching
                    )
                    scaled_displacement = sum(
                        abs(vertices[a][j] - vertices[b][j]) for a, b in matching
                    )
                    # Multiply displacement >= h/2 - (h-cross_count) by 2k.
                    slack = 2 * scaled_displacement - (k * h - 2 * k * (h - cross_count))
                    assert slack >= 0
                    min_scaled_coordinate_slack = (
                        slack if min_scaled_coordinate_slack is None
                        else min(min_scaled_coordinate_slack, slack)
                    )
                    coordinate_checks += 1
                fine_length = sum(
                    math.sqrt(squared_distance(vertices[a], vertices[b])) / k
                    for a, b in matching
                )
                for s in range(1, d + 1):
                    crossing_counts = [
                        sum(
                            (vertices[a][j] < k // 2) != (vertices[b][j] < k // 2)
                            for j in range(s)
                        )
                        for a, b in matching
                    ]
                    loss = sum(s - a for a in crossing_counts)
                    coarse_length = sum(math.sqrt(a) for a in crossing_counts)
                    energy_slack = 2 * math.sqrt(s) * (h * math.sqrt(s) - coarse_length) - loss
                    combined_slack = fine_length - (2 * coarse_length - 1.5 * h * math.sqrt(s))
                    assert energy_slack >= -1e-10
                    assert combined_slack >= -1e-10
                    min_energy_slack = min(min_energy_slack, energy_slack)
                    min_combined_slack = min(min_combined_slack, combined_slack)
                    energy_checks += 1
            for s in range(1, d + 1):
                cells = defaultdict(list)
                for i, x in enumerate(vertices):
                    label = tuple(int(x[j] >= k // 2) for j in range(s))
                    cells[label].append(i)
                profile_edges = []
                for label in sorted(cells):
                    complement = tuple(1 - a for a in label)
                    if label < complement:
                        left, right = list(cells[label]), list(cells[complement])
                        rng.shuffle(left)
                        rng.shuffle(right)
                        profile_edges.extend(zip(left, right))
                profile_matching = canon_matching(profile_edges)
                check_matching(profile_matching, n)
                for j in range(s):
                    assert all(
                        (vertices[a][j] < k // 2) != (vertices[b][j] < k // 2)
                        for a, b in profile_matching
                    )
                    total = sum(abs(vertices[a][j] - vertices[b][j]) for a, b in profile_matching)
                    assert 2 * total == h * k
                mean_length = sum(
                    math.sqrt(squared_distance(vertices[a], vertices[b])) / k
                    for a, b in profile_matching
                ) / h
                slack = mean_length - math.sqrt(s) / 2
                assert slack >= -1e-11
                min_profile_slack = min(min_profile_slack, slack)
                profile_checks += 1
                # An exactly attaining matching shifts each selected coordinate
                # by half the grid period and fixes all other coordinates.
                shift = [
                    index[tuple((x[j] + k // 2) % k if j < s else x[j] for j in range(d))]
                    for x in vertices
                ]
                assert all(shift[shift[i]] == i and shift[i] != i for i in range(n))
                equality_matching = canon_matching((i, shift[i]) for i in range(n) if i < shift[i])
                check_matching(equality_matching, n)
                assert all(
                    4 * squared_distance(vertices[a], vertices[b]) == s * k * k
                    for a, b in equality_matching
                )
                assert all(
                    (vertices[a][j] < k // 2) != (vertices[b][j] < k // 2)
                    for a, b in equality_matching for j in range(s)
                )
                equality_checks += 1
    return {
        "seed": SEED + 1,
        "random_matchings": random_matchings,
        "exact_coordinate_inequalities": coordinate_checks,
        "coarse_energy_inequalities": energy_checks,
        "combined_fine_coarse_inequalities": energy_checks,
        "complementary_orthant_profile_matchings": profile_checks,
        "exact_half_period_equality_matchings": equality_checks,
        "minimum_scaled_coordinate_slack": min_scaled_coordinate_slack,
        "minimum_energy_slack": round(min_energy_slack, 12),
        "minimum_combined_slack": round(min_combined_slack, 12),
        "minimum_profile_mean_slack": round(min_profile_slack, 12),
        "scope": "Coordinate inequalities and equality examples use exact integers; square-root inequalities are floating-point diagnostics.",
    }


def balanced_colorings(n, r):
    assert n % r == 0
    remaining = [n // r] * r
    colors = [0] * n

    def rec(i):
        if i == n:
            yield tuple(colors)
            return
        for color in range(r):
            if remaining[color]:
                colors[i] = color
                remaining[color] -= 1
                yield from rec(i + 1)
                remaining[color] += 1

    yield from rec(0)


def verify_balanced_coloring_counts():
    rows = []
    for n, r in ((4, 2), (4, 4), (6, 2), (6, 6), (8, 2), (8, 4)):
        assert r % 2 == 0 and n % r == 0
        h, a = n // 2, n // r
        matching = canon_matching(zip(range(0, n, 2), range(1, n, 2)))
        total = 0
        compatible = 0
        for colors in balanced_colorings(n, r):
            assert all(colors.count(c) == a for c in range(r))
            total += 1
            # Prescribed color involution: 0<->1, 2<->3, etc.
            if all((colors[x] ^ 1) == colors[y] for x, y in matching):
                compatible += 1
        total_numerator = math.factorial(n)
        total_denominator = math.factorial(a) ** r
        compatible_numerator = 2**h * math.factorial(h)
        compatible_denominator = math.factorial(a) ** (r // 2)
        assert total_numerator % total_denominator == 0
        assert compatible_numerator % compatible_denominator == 0
        assert total == total_numerator // total_denominator
        assert compatible == compatible_numerator // compatible_denominator
        rows.append({
            "vertices": n,
            "colors": r,
            "class_size": a,
            "balanced_colorings_enumerated": total,
            "compatible_colorings_enumerated": compatible,
            "formula": compatible_numerator // compatible_denominator,
        })
    return {
        "cases": len(rows),
        "balanced_colorings_enumerated": sum(row["balanced_colorings_enumerated"] for row in rows),
        "compatible_colorings_enumerated": sum(row["compatible_colorings_enumerated"] for row in rows),
        "compatibility": "Every fixed matching edge joins colors paired by c -> c xor 1.",
        "formula": "2^h h! / (a!)^(r/2), with h=N/2 and a=N/r",
        "rows": rows,
    }


def main():
    exhaustive = verify_exhaustive_four_vertices()
    randomized = verify_random_instances()
    routing = [verify_routing(d, k) for d in (1, 2, 3) for k in (2, 4, 6)]
    parameters = verify_parameters()
    sharpness = verify_sharpness_inequalities()
    counting = verify_balanced_coloring_counts()
    assert STATS["matching_cases"] == 594
    assert STATS["binary_tensor_entry_checks"] == 294 * 16
    assert STATS["assignment_problems"] == STATS["assignment_dual_certificates"]
    summary = {
        "status": "all checks passed",
        "python_dependencies": "standard library only",
        "exhaustive_four_vertex_checks": exhaustive,
        "randomized_and_structured_matching_checks": randomized,
        "routing_checks": routing,
        "parameter_checks": parameters,
        "sharpness_checks": sharpness,
        "balanced_coloring_count_checks": counting,
        "statistics": {k: round(v, 12) if isinstance(v, float) else v for k, v in STATS.items()},
        "scope": [
            "Exact integer primal-dual certificates verify every solved assignment.",
            "Exact group-preserving factor permutations verify matching-tensor isomorphisms.",
            "All 16 binary entries are checked in every exhaustive four-vertex case.",
            "Routing reversal and doubled edge congestion are checked exactly.",
            "Balanced-coloring counts are verified by full exact enumeration in six cases.",
            "Coordinate displacement lower bounds and half-period equality examples are checked exactly.",
            "Mean-length and RMS bounds are finite floating-point diagnostics.",
            "These checks do not prove the infinite-family theorem, Euclidean prices, or border monotonicity.",
            "The full direct-sum source tensor is never materialized.",
        ],
    }
    out = Path(__file__).resolve().parents[1] / "verification" / "summary.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": summary["status"],
        "matching_cases": STATS["matching_cases"],
        "certified_assignments": STATS["assignment_problems"],
        "binary_entry_checks": STATS["binary_tensor_entry_checks"],
        "routing_cases": len(routing),
        "parameter_cases": parameters["cases"],
        "sharpness_random_matchings": sharpness["random_matchings"],
        "counted_balanced_colorings": counting["balanced_colorings_enumerated"],
        "summary": str(out),
    }, indent=2))


if __name__ == "__main__":
    main()
