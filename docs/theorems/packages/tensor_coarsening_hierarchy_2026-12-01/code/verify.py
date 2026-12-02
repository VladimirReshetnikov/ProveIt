#!/usr/bin/env python3
"""Finite reproducibility checks for the tensor coarsening hierarchy.

Run from the archive root:
    python3 code/verify.py

Only Python's standard library is required.  Exact integer assignment
certificates, incidence tables, endpoint permutations, tensor coefficients,
and routing identities are checked.  Square-root/logarithmic inequalities
are numerical checks with a stated tolerance, not formal analytic proofs.

The mathematical construction:
  * grid point i represents (i+1/2)/k in each coordinate;
  * target edges pair i with k-1-i;
  * each color-pair block, including a loop block, is split into two
    disjoint equal-cardinality endpoint sets;
  * an exact minimum-squared-distance assignment supplies its matching;
  * the resulting color-pair counts are exactly those of the target.

The Hungarian routine returns integer dual potentials.  Every call checks
dual feasibility, complementary slackness and equality of primal and dual
objectives, so its optimality checks are independent of its control flow.

No numerical experiment in this file proves the imported Euclidean-price
theorem, a theorem for arbitrary dimension, or a literature novelty claim.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import product, permutations
from pathlib import Path
import json
import math
import platform
import random
import sys
import time

SEED = 20261201
TOL = 2e-12
ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "verification"


class Ledger:
    def __init__(self):
        self.counts = Counter()
        self.metrics = {}
        self.notes = []

    def require(self, condition, message, category="assertions"):
        self.counts[category] += 1
        if not condition:
            raise AssertionError(message)

    def lower_slack(self, name, slack):
        self.metrics[name] = min(self.metrics.get(name, math.inf), slack)
        self.require(slack >= -TOL, f"{name}: slack={slack}", "numeric_inequalities")


L = Ledger()


@dataclass
class Grid:
    k: int
    d: int

    def __post_init__(self):
        if self.k < 2 or self.k % 2:
            raise ValueError("The grid side length k must be positive and even.")
        self.vertices = tuple(product(range(self.k), repeat=self.d))
        self.index = {x: i for i, x in enumerate(self.vertices)}
        self.n = len(self.vertices)
        self.h = self.n // 2
        self.anti = tuple(
            self.index[tuple(self.k - 1 - a for a in x)]
            for x in self.vertices
        )
        self.target = tuple((u, v) for u, v in enumerate(self.anti) if u < v)

    def squared_cost(self, u, v):
        # Integer k^2 times the squared Euclidean distance.
        return sum((a - b) ** 2 for a, b in zip(self.vertices[u], self.vertices[v]))

    def length(self, u, v):
        return math.sqrt(self.squared_cost(u, v)) / self.k

    def mean_length(self, matching):
        return sum(self.length(u, v) for u, v in matching) / self.h


def canon(matching):
    return tuple(sorted((min(u, v), max(u, v)) for u, v in matching))


def check_perfect(grid, matching):
    endpoints = [x for e in matching for x in e]
    L.require(len(matching) == grid.h, "Wrong number of edges")
    L.require(sorted(endpoints) == list(range(grid.n)), "Not a perfect matching")
    L.require(all(u != v for u, v in matching), "Self-edge at an original party")


def hungarian(cost):
    """Minimum-cost square assignment with an exact integral dual certificate."""
    n = len(cost)
    if n == 0:
        return ()
    if any(len(row) != n for row in cost):
        raise ValueError("Square matrix required")
    u = [0] * (n + 1)
    v = [0] * (n + 1)
    p = [0] * (n + 1)
    way = [0] * (n + 1)
    # All costs are nonnegative integers; None is an exact +infinity sentinel.
    for i in range(1, n + 1):
        p[0] = i
        j0 = 0
        minimum = [None] * (n + 1)
        used = [False] * (n + 1)
        while True:
            used[j0] = True
            i0 = p[j0]
            delta = None
            j1 = 0
            for j in range(1, n + 1):
                if used[j]:
                    continue
                reduced = cost[i0 - 1][j - 1] - u[i0] - v[j]
                if minimum[j] is None or reduced < minimum[j]:
                    minimum[j] = reduced
                    way[j] = j0
                if delta is None or minimum[j] < delta:
                    delta = minimum[j]
                    j1 = j
            if delta is None:
                raise AssertionError("No augmenting column")
            for j in range(n + 1):
                if used[j]:
                    u[p[j]] += delta
                    v[j] -= delta
                elif minimum[j] is not None:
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
    answer = [None] * n
    for j in range(1, n + 1):
        answer[p[j] - 1] = j - 1

    L.require(sorted(answer) == list(range(n)), "Assignment is not bijective")
    primal = sum(cost[i][answer[i]] for i in range(n))
    dual = sum(u[1:]) + sum(v[1:])
    L.require(primal == dual, "Primal and dual objective differ")
    for i in range(n):
        for j in range(n):
            L.require(u[i + 1] + v[j + 1] <= cost[i][j],
                      "Assignment dual infeasible", "assignment_dual_checks")
        L.require(u[i + 1] + v[answer[i] + 1] == cost[i][answer[i]],
                  "Complementary slackness failed", "assignment_dual_checks")
    L.counts["certified_assignment_instances"] += 1
    return tuple(answer)


def incidence(matching, colors):
    return Counter(tuple(sorted((colors[u], colors[v]))) for u, v in matching)


def construct_matching(grid, colors):
    """Deterministic matching with the target's full color-pair table."""
    if len(colors) != grid.n:
        raise ValueError("One color per vertex required")
    names = sorted(set(colors))
    groups = {c: [v for v, color in enumerate(colors) if color == c] for c in names}
    table = incidence(grid.target, colors)
    slots = {}
    for c in names:
        offset = 0
        group = groups[c]
        for other in names:
            size = table[tuple(sorted((c, other)))]
            if other == c:
                slots[c, c, 0] = group[offset:offset + size]
                slots[c, c, 1] = group[offset + size:offset + 2 * size]
                offset += 2 * size
            else:
                slots[c, other] = group[offset:offset + size]
                offset += size
        L.require(offset == len(group), "Color degree identity failed")
    edges = []
    for c in names:
        for other in names:
            if other < c:
                continue
            size = table[c, other]
            if not size:
                continue
            if c == other:
                left, right = slots[c, c, 0], slots[c, c, 1]
            else:
                left, right = slots[c, other], slots[other, c]
            L.require(len(left) == len(right) == size, "Wrong endpoint subset size")
            L.require(set(left).isdisjoint(right), "Endpoint subsets overlap")
            matrix = [[grid.squared_cost(u, v) for v in right] for u in left]
            assignment = hungarian(matrix)
            block = [(left[i], right[j]) for i, j in enumerate(assignment)]
            edges.extend(block)
            actual = sum(grid.length(u, v) for u, v in block) / size
            bound = math.sqrt(2 * math.log(grid.n / size)) + math.sqrt(grid.d) / grid.k
            L.lower_slack("equal_subset_transport_slack", bound - actual)
    result = canon(edges)
    check_perfect(grid, result)
    L.require(incidence(result, colors) == table, "Color-pair incidence differs")
    L.counts["constructed_partition_matchings"] += 1
    return result


def grouped_isomorphism(grid, source, colors):
    """Map each source factor to a target factor inside the same color group.

    If sigma[u]=v, the q-dimensional factor originally at source vertex u
    is placed at target vertex v after grouping.  This factor permutation
    carries every source wire to a target wire, including same-group wires.
    """
    def edge_classes(matching):
        result = defaultdict(list)
        for u, v in matching:
            if (colors[u], u) > (colors[v], v):
                u, v = v, u
            result[tuple(sorted((colors[u], colors[v])))].append((u, v))
        return {key: sorted(value) for key, value in result.items()}

    src, dst = edge_classes(source), edge_classes(grid.target)
    L.require(set(src) == set(dst), "Different edge types")
    sigma = [None] * grid.n
    for key in sorted(src):
        L.require(len(src[key]) == len(dst[key]), "Different edge multiplicities")
        for (a, b), (x, y) in zip(src[key], dst[key]):
            sigma[a], sigma[b] = x, y
    L.require(sorted(sigma) == list(range(grid.n)), "Factor map is not a permutation")
    L.require(all(colors[u] == colors[sigma[u]] for u in range(grid.n)),
              "Factor map leaves its merged party")
    L.require(canon((sigma[u], sigma[v]) for u, v in source) == grid.target,
              "Factor map does not carry source matching to target")
    L.counts["grouped_local_isomorphisms"] += 1
    return tuple(sigma)


def coefficient(matching, mask):
    return int(all(((mask >> u) & 1) == ((mask >> v) & 1) for u, v in matching))


def check_binary_coefficients(grid, source, sigma):
    """Check every q=2 coefficient under the grouped factor permutation."""
    for target_mask in range(1 << grid.n):
        source_mask = sum(((target_mask >> sigma[u]) & 1) << u for u in range(grid.n))
        L.require(coefficient(source, source_mask) == coefficient(grid.target, target_mask),
                  "Binary coefficient identity failed", "binary_coefficients")
    L.counts["exhaustive_binary_tensor_identities"] += 1


def entropy_bounds(grid, colors, matching):
    multiplicities = incidence(grid.target, colors)
    r = len(set(colors))
    p = [m / grid.h for m in multiplicities.values()]
    entropy = -sum(a * math.log(a) for a in p)
    rounding = math.sqrt(grid.d) / grid.k
    pair_profile = sum(a * math.sqrt(2 * math.log(2 / a)) for a in p) + rounding
    entropy_profile = math.sqrt(2 * (math.log(2) + entropy)) + rounding
    universal = math.sqrt(2 * math.log(r * (r + 1))) + rounding
    actual = grid.mean_length(matching)
    L.lower_slack("pair_profile_bound_slack", pair_profile - actual)
    L.lower_slack("entropy_profile_bound_slack", entropy_profile - actual)
    L.lower_slack("universal_color_bound_slack", universal - actual)
    L.lower_slack("jensen_entropy_slack", entropy_profile - pair_profile)
    L.lower_slack("entropy_cardinality_slack", math.log(r * (r + 1) / 2) - entropy)
    L.counts["entropy_profile_instances"] += 1


def set_partitions(n):
    """Restricted-growth strings: each unlabeled partition occurs exactly once."""
    if n == 0:
        yield ()
        return
    colors = [0] * n
    def visit(i, largest):
        if i == n:
            yield tuple(colors)
            return
        for c in range(largest + 2):
            colors[i] = c
            yield from visit(i + 1, max(largest, c))
    yield from visit(1, 0)


def all_perfect_matchings(vertices):
    vertices = tuple(vertices)
    if not vertices:
        yield ()
        return
    first = vertices[0]
    for j in range(1, len(vertices)):
        other = vertices[j]
        remaining = vertices[1:j] + vertices[j + 1:]
        for rest in all_perfect_matchings(remaining):
            yield ((first, other),) + rest


def normalized_colors(colors):
    names = {}
    return tuple(names.setdefault(c, len(names)) for c in colors)


def assignment_self_checks(rng):
    # Independent brute-force optimum checks, in addition to every dual proof.
    for n in range(1, 8):
        for _ in range(5):
            cost = [[rng.randrange(30) for _ in range(n)] for _ in range(n)]
            chosen = hungarian(cost)
            actual = sum(cost[i][chosen[i]] for i in range(n))
            expected = min(sum(cost[i][p[i]] for i in range(n)) for p in permutations(range(n)))
            L.require(actual == expected, "Hungarian disagrees with brute force")
            L.counts["bruteforce_assignment_optima"] += 1


def exhaustive_partition_checks():
    grid = Grid(2, 3)
    by_groups = Counter()
    for colors in set_partitions(grid.n):
        r = max(colors) + 1
        source = construct_matching(grid, colors)
        sigma = grouped_isomorphism(grid, source, colors)
        entropy_bounds(grid, colors, source)
        check_binary_coefficients(grid, source, sigma)
        by_groups[r] += 1
    L.require(sum(by_groups.values()) == 4140, "Bell(8) enumeration count is wrong")
    L.require(sum(v for r, v in by_groups.items() if r <= 4) == 2795,
              "Number of partitions into at most four groups is wrong")
    L.counts["eight_vertex_partitions"] = sum(by_groups.values())
    L.counts["eight_vertex_partitions_at_most_four_groups"] = 2795
    return {str(r): by_groups[r] for r in sorted(by_groups)}


def random_partition_checks(rng):
    specs = [(4, 2, 100), (4, 3, 100), (6, 2, 60), (2, 4, 60)]
    report = []
    for k, d, repeats in specs:
        grid = Grid(k, d)
        for j in range(repeats):
            r = [1, 2, 3, 4, 5, 8, 12][j % 7]
            colors = normalized_colors([rng.randrange(min(r, grid.n)) for _ in range(grid.n)])
            source = construct_matching(grid, colors)
            grouped_isomorphism(grid, source, colors)
            entropy_bounds(grid, colors, source)
        report.append({"k": k, "d": d, "N": grid.n, "colorings": repeats})
        L.counts["random_partition_colorings"] += repeats
    return report


def stage_permutations(grid):
    def a(i):
        return i + 1 if i % 2 == 0 else i - 1
    def b(i):
        if i in (0, grid.k - 1):
            return i
        return i + 1 if i % 2 else i - 1
    pa = tuple(grid.index[tuple(a(i) for i in x)] for x in grid.vertices)
    pb = tuple(grid.index[tuple(b(i) for i in x)] for x in grid.vertices)
    ma = canon((i, j) for i, j in enumerate(pa) if i < j)
    mb_edges = [(i, j) for i, j in enumerate(pb) if i < j]
    for i, j in enumerate(pb):
        if i != j:
            continue
        x = grid.vertices[i]
        L.require(all(a in (0, grid.k - 1) for a in x), "Unexpected fixed point of B")
        flipped = (grid.k - 1 - x[0],) + x[1:]
        v = grid.index[flipped]
        if i < v:
            mb_edges.append((i, v))
    mb = canon(mb_edges)
    check_perfect(grid, ma)
    check_perfect(grid, mb)
    L.require(all(pa[pa[i]] == i and pa[i] != i for i in range(grid.n)),
              "A is not a fixed-point-free involution")
    L.require(all(pb[pb[i]] == i for i in range(grid.n)), "B is not an involution")
    # Completion edges are supplied in M_B but unused by the permutation B.
    L.require(len([i for i in range(grid.n) if pb[i] == i]) == 2 ** grid.d,
              "Corner fixed set has the wrong size")
    moving_bound = math.sqrt(grid.d) / grid.k
    completion_bound = (grid.k - 1) / grid.k
    L.lower_slack("routing_A_mean_slack", moving_bound - grid.mean_length(ma))
    L.lower_slack("routing_B_mean_slack",
                  max(moving_bound, completion_bound) - grid.mean_length(mb))
    return pa, pb, ma, mb


def routing_checks():
    specs = [(2, d) for d in range(1, 6)]
    specs += [(4, d) for d in range(1, 5)]
    specs += [(6, d) for d in range(1, 4)]
    specs += [(8, d) for d in range(1, 4)]
    report = []
    for k, d in specs:
        grid = Grid(k, d)
        pa, pb, ma, mb = stage_permutations(grid)
        all_positions = list(range(grid.n))
        # One trajectory for each unordered antipodal pair.
        selected = [u for u, _ in grid.target]
        current = {u: u for u in selected}
        paths = {u: [] for u in selected}
        wire_uses = set()
        max_congestion = 0
        for step in range(k):
            perm = pa if step % 2 == 0 else pb
            matching = set(ma if step % 2 == 0 else mb)
            L.require(len(set(current.values())) == grid.h, "Trajectories collided before stage")
            edge_traffic = defaultdict(list)
            for token, position in current.items():
                new = perm[position]
                if new != position:
                    edge = tuple(sorted((position, new)))
                    L.require(edge in matching, "Moving edge absent from stage matching")
                    edge_traffic[edge].append((token, position, new))
            for edge, traversals in edge_traffic.items():
                max_congestion = max(max_congestion, len(traversals))
                L.require(len(traversals) <= 2, "Stage wire congestion exceeds two")
                for copy, (token, position, new) in enumerate(sorted(traversals)):
                    wire = (step, copy, edge)
                    L.require(wire not in wire_uses, "Wire copy used twice")
                    wire_uses.add(wire)
                    paths[token].append((position, new, wire))
            current = {token: perm[position] for token, position in current.items()}
            all_positions = [perm[x] for x in all_positions]
        L.require(tuple(all_positions) == grid.anti, "Brickwork stages do not reverse the grid")
        L.require(all(current[u] == grid.anti[u] for u in selected), "Selected path misses target")
        for token, path in paths.items():
            here = token
            for before, after, wire in path:
                L.require(before == here, "Path is discontinuous")
                here = after
            L.require(here == grid.anti[token], "Path endpoint mismatch")
            L.counts["routed_target_pairs"] += 1

        # In small examples, every assignment of q=2 labels to target pairs
        # gives exactly one prescribed labeling of all used path wires.
        if grid.n <= 8:
            for mask in range(1 << grid.h):
                wire_values = {}
                for bit, token in enumerate(selected):
                    value = (mask >> bit) & 1
                    for before, after, wire in paths[token]:
                        L.require(wire not in wire_values, "Two paths share a wire factor")
                        wire_values[wire] = value
                for bit, token in enumerate(selected):
                    value = (mask >> bit) & 1
                    L.require(all(wire_values[wire] == value for _, _, wire in paths[token]),
                              "Path equality maps do not preserve the target label")
                L.counts["binary_routing_labelings"] += 1

        report.append({"k": k, "d": d, "N": grid.n, "stages": k,
                       "source_copies": 2 * k, "target_pairs": grid.h,
                       "max_stage_congestion": max_congestion,
                       "A_mean_length": grid.mean_length(ma),
                       "B_mean_length": grid.mean_length(mb)})
        L.counts["routing_grid_instances"] += 1
    return report


def sign_coloring(grid, t):
    return tuple(sum(int(x[i] >= grid.k // 2) << i for i in range(t))
                 for x in grid.vertices)


def sign_checks():
    report = []
    for k, d in [(2, 3), (4, 2), (4, 3), (6, 2), (2, 5)]:
        grid = Grid(k, d)
        for t in range(1, d + 1):
            colors = sign_coloring(grid, t)
            chosen = construct_matching(grid, colors)
            grouped_isomorphism(grid, chosen, colors)
            exact_coordinate_sums = [
                sum(abs(grid.vertices[u][i] - grid.vertices[v][i]) for u, v in chosen)
                for i in range(t)
            ]
            L.require(all(2 * total == grid.h * grid.k for total in exact_coordinate_sums),
                      "Complementary signs do not have mean coordinate displacement 1/2")
            lower = math.sqrt(t) / 2
            L.lower_slack("sign_partition_lower_slack", grid.mean_length(chosen) - lower)
            # A half-grid translation attains the lower bound exactly.
            shifted = []
            for u, x in enumerate(grid.vertices):
                y = tuple((a + grid.k // 2) % grid.k if i < t else a
                          for i, a in enumerate(x))
                v = grid.index[y]
                if u < v:
                    shifted.append((u, v))
            shifted = canon(shifted)
            check_perfect(grid, shifted)
            L.require(incidence(shifted, colors) == incidence(grid.target, colors),
                      "Half-grid translation has wrong incidence counts")
            L.require(all(4 * grid.squared_cost(u, v) == t * grid.k ** 2
                          for u, v in shifted),
                      "Half-grid translation has wrong squared edge length")
            L.require(abs(grid.mean_length(shifted) - lower) <= TOL,
                      "Half-grid translation does not attain the bound")
            # The optimal squared-cost assignment also attains constant length.
            L.require(abs(grid.mean_length(chosen) - lower) <= TOL,
                      "Constructed sign matching does not attain the lower bound")
            report.append({"k": k, "d": d, "t": t, "colors": 2 ** t,
                           "minimum_mean_length": lower,
                           "constructed_mean_length": grid.mean_length(chosen)})
            L.counts["exact_sign_partition_instances"] += 1
    return report


def finite_alphabet_checks(rng):
    grid = Grid(2, 3)
    matchings = [canon(m) for m in all_perfect_matchings(range(grid.n))]
    L.require(len(matchings) == 105 == len(set(matchings)), "Matching enumeration failed")
    records = []
    for t in (1, 2, 3):
        colors = sign_coloring(grid, t)
        data = []
        for matching in matchings:
            hamming = [
                (colors[u] ^ colors[v]).bit_count() for u, v in matching
            ]
            A = sum(math.sqrt(z) for z in hamming)
            B = sum(t - z for z in hamming)
            length = grid.mean_length(matching)
            L.lower_slack("hamming_deficit_slack",
                          2 * math.sqrt(t) * (grid.h * math.sqrt(t) - A) - B)
            L.lower_slack("spatial_deficit_slack",
                          length - (math.sqrt(t) / 2 - B / (grid.h * math.sqrt(t))))
            data.append((A, length))
            L.counts["finite_alphabet_pointwise_matching_checks"] += 1
        passing = 0
        tested = 0
        for _ in range(200):
            size = rng.randint(1, 12)
            library = rng.sample(range(len(matchings)), size)
            for b in (1, 2, 4, 8, 16, 32):
                log_q = b * math.log(2)
                exponents = [data[i][0] / t for i in library]
                largest = max(exponents)
                logq_sum = largest + math.log(sum(
                    math.exp(log_q * (x - largest)) for x in exponents
                )) / log_q
                tested += 1
                if logq_sum + TOL < grid.h / math.sqrt(t):
                    continue
                # This condition checks only the necessary spectral inequality,
                # not actual merged tensor convertibility of an arbitrary library.
                lower = math.sqrt(t) / 2 - 2 * t * math.log(size) / (grid.h * log_q)
                largest_length = max(data[i][1] for i in library)
                L.lower_slack("finite_alphabet_library_bound_slack",
                              largest_length - lower)
                passing += 1
        records.append({"t": t, "libraries_and_alphabets_tested": tested,
                        "passing_spectral_inequality": passing})
        L.counts["finite_alphabet_libraries_tested"] += tested
        L.counts["finite_alphabet_library_implications_checked"] += passing
    return records


def scalar_parameter_checks():
    records = []
    # These test the optimized parameters from tensor_audit.md / the paper.
    for d in (32, 64, 128, 256, 512, 1024):
        candidates = {2, 3, 4, 8, 16, 32, 64, 128, 256, 1024}
        for fraction in (32, 24, 20, 16):
            candidates.add(max(2, math.floor(math.exp(d / fraction)) - 1))
        for r in sorted(candidates):
            ell = math.log(r + 1)
            if ell > d / 16 + TOL:
                continue
            D = d / ell
            k = 2 * math.ceil(math.sqrt(D) / 2)
            b = math.ceil(d * math.log2(r + 1))
            # log(N)=d log(k), without constructing this enormous grid.
            L.require(k % 2 == 0 and k >= 4, "Invalid optimized grid")
            L.lower_slack("optimized_rounding_slack", math.sqrt(ell) - math.sqrt(d) / k)
            L.lower_slack("optimized_color_length_slack",
                          3 * math.sqrt(ell)
                          - math.sqrt(2 * math.log(r * (r + 1)))
                          - math.sqrt(d) / k)
            L.lower_slack("optimized_routing_cost_slack", 3 * math.sqrt(D) - 2 * k)
            L.lower_slack("optimized_lower_constant_slack",
                          math.sqrt(d) / (2 * (3 * math.sqrt(ell) + 2))
                          - math.sqrt(D) / 10)
            # W*log_q L/h <= 2 follows from L<=(r+1)^N and this scalar.
            overhead_upper = 2 * d * (1 - 1 / k) * math.log2(r + 1) / b
            L.lower_slack("block_tag_overhead_slack", 2 - overhead_upper)
            t = r.bit_length() - 1
            L.lower_slack("finite_alphabet_sharpness_constant_slack",
                          math.sqrt(t) / 4 - 4 * t / d)
            records.append({"d": d, "r": str(r), "ell": ell, "k": k, "b": b,
                            "log_N": d * math.log(k), "upper_copy_cost": 2 * k,
                            "proven_lower_constant": math.sqrt(D) / 10})
            L.counts["scalar_parameter_instances"] += 1
    return records


def main():
    start = time.perf_counter()
    rng = random.Random(SEED)
    assignment_self_checks(rng)
    partition_counts = exhaustive_partition_checks()
    random_grids = random_partition_checks(rng)
    routing = routing_checks()
    signs = sign_checks()
    alphabet = finite_alphabet_checks(rng)
    parameters = scalar_parameter_checks()
    elapsed = time.perf_counter() - start
    OUT.mkdir(parents=True, exist_ok=True)
    summary = {
        "status": "PASS",
        "scope": ("Finite exact combinatorial checks plus floating-point checks of explicit "
                  "inequalities; not a proof of the general theorem or imported input."),
        "python": platform.python_version(),
        "dependencies": "Python standard library only",
        "seed": SEED,
        "numeric_tolerance": TOL,
        "elapsed_seconds": elapsed,
        "counts": dict(sorted(L.counts.items())),
        "minimum_numeric_slacks": dict(sorted(L.metrics.items())),
        "partitions_of_eight_by_number_of_groups": partition_counts,
        "random_grid_tests": random_grids,
        "routing_tests": routing,
        "sign_partition_tests": signs,
        "finite_alphabet_tests": alphabet,
        "optimized_parameter_tests": parameters,
        "limitations": [
            "Finite data do not establish the transport inequality in all dimensions.",
            "The Euclidean spectral-point theorem is assumed, not checked by this program.",
            "No Lean formalization is produced.",
            "Passing a scalar spectral test is not asserted to prove convertibility.",
            "No deterministic LOCC or norm-approximation assertion is tested.",
        ],
    }
    text = [
        "Tensor coarsening hierarchy: reproducibility checks",
        "Command: python3 code/verify.py",
        f"Status: PASS; Python {platform.python_version()}; standard library only",
        f"Seed: {SEED}; numeric tolerance: {TOL:g}",
        f"Elapsed: {elapsed:.3f} seconds",
        "",
        "Exact and numerical verification totals:",
    ]
    text += [f"  {key}: {value}" for key, value in sorted(L.counts.items())]
    text += ["", "Minimum numerical slacks (negative values within tolerance are rounding):"]
    text += [f"  {key}: {value:.17g}" for key, value in sorted(L.metrics.items())]
    text += [
        "",
        "Every integer assignment has a checked primal-dual optimum certificate.",
        "All 4,140 set partitions of the eight-vertex cube were checked.",
        "All 256 binary coefficients were checked for each corresponding local isomorphism.",
        "Routing uses labeled wire copies; completion edges at fixed B vertices are unused.",
        "These are finite checks, not proofs of the general analytic or spectral theorem.",
    ]
    (OUT / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    (OUT / "run.txt").write_text("\n".join(text) + "\n", encoding="utf-8")
    print("\n".join(text))


if __name__ == "__main__":
    main()

