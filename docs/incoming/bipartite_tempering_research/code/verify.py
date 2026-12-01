#!/usr/bin/env python3
"""Reproducible, exact finite checks for the accompanying graphon paper.

Requires only Python 3.10+ and its standard library. Run from any directory:
    python3 code/verify.py

These are checks of graph data, finite kernels, and algebra. They neither prove
the continuum theorem nor construct/verify the source's Sidorenko witness.
All comparisons relevant to pass/fail use integers or fractions.Fraction.
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import lcm
from pathlib import Path
import random
import sys
import time


ROOT = Path(__file__).resolve().parent.parent


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def rational(value):
    return str(Q(value))


class Kernel:
    """A finite rational symmetric kernel on a weighted probability space."""

    def __init__(self, weights, matrix, label):
        self.weights = tuple(map(Q, weights))
        self.matrix = tuple(tuple(map(Q, row)) for row in matrix)
        self.q = len(self.weights)
        self.label = label
        require(all(w > 0 for w in self.weights), "positive type weights")
        require(sum(self.weights) == 1, "weights sum to one")
        require(len(self.matrix) == self.q, "matrix has correct size")
        require(all(len(row) == self.q for row in self.matrix), "square matrix")
        for i, j in product(range(self.q), repeat=2):
            require(0 <= self.matrix[i][j] <= 1, "kernel range")
            require(self.matrix[i][j] == self.matrix[j][i], "symmetry")
        self.weight_den = lcm(*(w.denominator for w in self.weights))
        self.entry_den = lcm(*(x.denominator for row in self.matrix for x in row))
        self.a = tuple(int(w * self.weight_den) for w in self.weights)
        self.b = tuple(tuple(int(x * self.entry_den) for x in row)
                       for row in self.matrix)
        self.p = sum(self.weights[i] * self.weights[j] * self.matrix[i][j]
                     for i, j in product(range(self.q), repeat=2))
        self.s2 = sum(self.weights[i] * self.weights[j]
                      * (self.matrix[i][j] - self.p) ** 2
                      for i, j in product(range(self.q), repeat=2))

    def hom(self, vertex_count, edges):
        """Exact weighted homomorphism density by exhaustive assignments."""
        total = 0
        for assignment in product(range(self.q), repeat=vertex_count):
            term = 1
            for c in assignment:
                term *= self.a[c]
            for u, v in edges:
                term *= self.b[assignment[u]][assignment[v]]
                if term == 0:
                    break
            total += term
        den = self.weight_den ** vertex_count * self.entry_den ** len(edges)
        return Q(total, den)

    def incidence_hom(self, point_count, faces):
        """Integrate face vertices first; sum only over point assignments.

        t(H,W) = sum_x prod_i w[x_i]
                   prod_face(sum_c w[c] prod_(i in face) W[x_i,c]).
        This identity is checked against direct enumeration on small systems.
        """
        incidences = sum(map(len, faces))
        total = 0
        for assignment in product(range(self.q), repeat=point_count):
            term = 1
            for c in assignment:
                term *= self.a[c]
            for face in faces:
                center_sum = 0
                for c in range(self.q):
                    center_term = self.a[c]
                    for i in face:
                        center_term *= self.b[assignment[i]][c]
                    center_sum += center_term
                term *= center_sum
                if term == 0:
                    break
            total += term
        den = (self.weight_den ** (point_count + len(faces))
               * self.entry_den ** incidences)
        return Q(total, den)


def incidence_edges(point_count, faces):
    return tuple((i, point_count + j)
                 for j, face in enumerate(faces) for i in face)


def verify_source_graph(data):
    faces = tuple(tuple(face) for face in data["faces"])
    point_count = data["point_count"]
    require(point_count == 13 and len(faces) == 22, "13 points, 22 faces")
    require(all(len(set(face)) == len(face) == 3 for face in faces), "triples")
    require(len(set(faces)) == 22, "distinct faces")
    require(set().union(*(set(face) for face in faces)) == set(range(13)),
            "point labels exactly 0 through 12")
    edges = incidence_edges(point_count, faces)
    n = point_count + len(faces)
    require(n == 35 and len(edges) == len(set(edges)) == 66,
            "simple incidence graph with 35 vertices and 66 edges")
    require(all(u < point_count <= v for u, v in edges), "bipartition")
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    visited = {0}
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v in adjacency[u] - visited:
            visited.add(v)
            queue.append(v)
    require(len(visited) == n, "connected")
    girth = n + 1
    for source in range(n):
        distance = [-1] * n
        parent = [-1] * n
        distance[source] = 0
        queue = deque([source])
        while queue:
            u = queue.popleft()
            for v in adjacency[u]:
                if distance[v] < 0:
                    distance[v] = distance[u] + 1
                    parent[v] = u
                    queue.append(v)
                elif parent[u] != v:
                    girth = min(girth, distance[u] + distance[v] + 1)
    require(girth == 4, "girth four")
    point_degrees = [len(adjacency[i]) for i in range(point_count)]
    face_degrees = [len(adjacency[i]) for i in range(point_count, n)]
    require(Counter(point_degrees) == {4: 3, 5: 6, 6: 4}, "point degrees")
    require(face_degrees == [3] * 22, "face degrees")
    point_pairs = Counter(pair for face in faces for pair in combinations(face, 2))
    require(len(point_pairs) == 33 and set(point_pairs.values()) == {2},
            "33 point pairs, each incident with exactly two faces")
    return {
        "vertices": n, "edges": len(edges), "bipartition_sizes": [13, 22],
        "connected": True, "girth": girth,
        "point_degrees_in_label_order": point_degrees,
        "point_degree_histogram": dict(sorted(Counter(point_degrees).items())),
        "face_degree_histogram": dict(Counter(face_degrees)),
        "point_pairs": len(point_pairs), "face_multiplicity_per_point_pair": 2,
    }


def make_kernels():
    values = tuple(Q(i, 4) for i in range(5))
    kernels = []
    for weight in (Q(1, 4), Q(1, 3), Q(1, 2), Q(2, 3), Q(3, 4)):
        for x, y, z in product(values, repeat=3):
            kernel = Kernel((weight, 1 - weight), ((x, y), (y, z)),
                            f"two_type:w={weight};W={x},{y},{z}")
            if 0 < kernel.p <= Q(1, 2):
                kernels.append(kernel)
    # Three-type cases exercise nonuniform weights and more general kernels.
    rng = random.Random(1612026)
    for idx in range(80):
        weights = rng.choice(((Q(1, 3),) * 3,
                              (Q(1, 2), Q(1, 3), Q(1, 6)),
                              (Q(1, 4), Q(1, 4), Q(1, 2))))
        matrix = [[Q(0)] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(i, 3):
                matrix[i][j] = matrix[j][i] = rng.choice(values)
        kernel = Kernel(weights, matrix, f"three_type:seed=1612026;index={idx}")
        # Scale if needed; exact rational arithmetic preserves the specification.
        if kernel.p > Q(1, 2):
            kernel = Kernel(weights, [[x / 2 for x in row] for row in matrix],
                            kernel.label + ";scaled_by=1/2")
        if kernel.p > 0:
            kernels.append(kernel)
    return kernels


def make_motifs():
    pairs = tuple(combinations(range(4), 2))
    motifs = [(f"four_vertex_edge_mask_{mask:02d}", 4,
               tuple(edge for j, edge in enumerate(pairs) if (mask >> j) & 1))
              for mask in range(64)]
    motifs.extend([
        ("triangle", 3, ((0, 1), (1, 2), (0, 2))),
        ("cycle_5", 5, tuple((i, (i + 1) % 5) for i in range(5))),
        ("cycle_6", 6, tuple((i, (i + 1) % 6) for i in range(6))),
        ("path_5", 5, tuple((i, i + 1) for i in range(4))),
        ("star_5", 5, tuple((0, i) for i in range(1, 5))),
        ("triangle_with_two_edge_tail", 5,
         ((0, 1), (1, 2), (0, 2), (2, 3), (3, 4))),
        ("two_triangles_sharing_vertex", 5,
         ((0, 1), (1, 2), (0, 2), (0, 3), (3, 4), (0, 4))),
        ("complete_bipartite_3_3", 6,
         tuple((i, j) for i in range(3) for j in range(3, 6))),
        ("three_disjoint_edges", 6, ((0, 1), (2, 3), (4, 5))),
    ])
    return motifs


def verify_cubic(kernels, motifs):
    counts = Counter()
    by_motif = {}
    examples = []
    for name, n, edges in motifs:
        positive = 0
        for kernel in kernels:
            density = kernel.hom(n, edges)
            delta = kernel.p ** len(edges) - density
            counts["all_cases"] += 1
            if delta > 0:
                positive += 1
                counts["positive_deficit_cases"] += 1
                left = delta ** 2 * (1 - kernel.p) ** 6
                right = kernel.s2 ** 3
                require(left <= right, f"cubic bound failed: {name}, {kernel.label}")
                if name in ("triangle", "cycle_5") and len(examples) < 8:
                    examples.append({
                        "motif": name, "kernel": kernel.label,
                        "p": rational(kernel.p), "hom_density": rational(density),
                        "delta": rational(delta), "variance": rational(kernel.s2),
                        "left_delta_squared_times_one_minus_p_to_six": rational(left),
                        "right_variance_cubed": rational(right),
                    })
            elif delta == 0:
                counts["zero_deficit_cases"] += 1
            else:
                counts["negative_deficit_cases"] += 1
        by_motif[name] = positive
    require(counts["positive_deficit_cases"] > 100,
            "suite must include many nontrivial lower-tail checks")
    # A named, transparent lower-tail example for the triangle.
    balanced = Kernel((Q(1, 2), Q(1, 2)), ((0, 1), (1, 0)),
                      "balanced_complete_bipartite")
    triangle = ((0, 1), (1, 2), (0, 2))
    require(balanced.p == Q(1, 2) and balanced.hom(3, triangle) == 0,
            "triangle has zero density in a bipartite kernel")
    delta = balanced.p ** 3
    left = delta ** 2 * (1 - balanced.p) ** 6
    right = balanced.s2 ** 3
    require(left == Q(1, 4096) and right == Q(1, 64) and left <= right,
            "explicit triangle example")
    return {
        "inequality": "delta^2*(1-p)^6 <= (integral (W-p)^2)^3, when delta>0 and p<=1/2",
        "kernel_count": len(kernels), "motif_count": len(motifs),
        "counts": dict(counts), "positive_deficit_counts_by_motif": by_motif,
        "sample_positive_deficit_cases": examples,
        "balanced_bipartite_triangle_case": {
            "p": "1/2", "hom_density": "0", "delta": "1/8",
            "variance": "1/4", "left": rational(left), "right": rational(right),
        },
    }


def verify_incidence_formula(data, kernels):
    systems = [(3, ((0, 1, 2),)),
               (4, ((0, 1, 2), (0, 1, 3))),
               (5, ((0, 1, 2), (2, 3, 4)))]
    small_count = 0
    for point_count, faces in systems:
        edges = incidence_edges(point_count, faces)
        for kernel in kernels[::19]:
            direct = kernel.hom(point_count + len(faces), edges)
            reduced = kernel.incidence_hom(point_count, faces)
            require(direct == reduced, "face-integration identity")
            small_count += 1
    faces = tuple(tuple(face) for face in data["faces"])
    test_kernels = [
        Kernel((Q(1, 2), Q(1, 2)), ((Q(1, 3),) * 2,) * 2,
               "constant_1/3"),
        Kernel((Q(1, 2), Q(1, 2)), ((Q(1, 2),) * 2,) * 2,
               "constant_1/2"),
        Kernel((Q(1, 2), Q(1, 2)), ((0, 1), (1, 0)),
               "balanced_complete_bipartite"),
        Kernel((Q(1, 3), Q(2, 3)), ((0, 1), (1, 0)),
               "unbalanced_complete_bipartite"),
        Kernel((Q(1, 2), Q(1, 2)), ((Q(1, 4), Q(3, 4)),
                                     (Q(3, 4), Q(1, 4))),
               "balanced_mixed_two_type"),
    ]
    rows = []
    for kernel in test_kernels:
        value = kernel.incidence_hom(data["point_count"], faces)
        if kernel.label.startswith("constant_"):
            require(value == kernel.matrix[0][0] ** 66, "constant H density")
        if "complete_bipartite" in kernel.label:
            w0, w1 = kernel.weights
            require(value == w0 ** 13 * w1 ** 22 + w1 ** 13 * w0 ** 22,
                    "connected bipartite H density")
        delta = kernel.p ** 66 - value
        if delta > 0:
            require(delta ** 2 * (1 - kernel.p) ** 6 <= kernel.s2 ** 3,
                    "H finite-kernel cubic check")
        rows.append({"kernel": kernel.label, "p": rational(kernel.p),
                     "hom_density": rational(value),
                     "delta": rational(delta)})
    return {"direct_versus_reduced_checks": small_count,
            "full_H_two_type_evaluations": rows,
            "source_counterexample_tested": False}


def poly_multiply(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def verify_barrier_algebra():
    expected = [Q(4, 27), Q(0), Q(-1), Q(1)]
    actual = poly_multiply(poly_multiply([Q(-2, 3), Q(1)],
                                         [Q(-2, 3), Q(1)]),
                           [Q(1, 3), Q(1)])
    require(actual == expected, "barrier polynomial factorization")
    z = Q(2, 3)
    require(z ** 3 - z ** 2 == Q(-4, 27), "barrier minimum value")
    require(3 * z ** 2 - 2 * z == 0, "barrier derivative at 2/3")
    # Exact parameterized substitutions, independent of floating-point logarithms.
    parameter_checks = 0
    for p in (Q(1, 10), Q(1, 4), Q(1, 3), Q(1, 2)):
        for beta in (Q(1, 2), Q(1), Q(3), Q(10)):
            c = (1 - p) ** 2
            x = Q(2, 3) * c / beta  # x = q^(1/3)
            a = x ** 3
            b = Q(4, 27) * c ** 3 / beta ** 2
            require(beta * a - c * x ** 2 == -b, "barrier a,b identity")
            parameter_checks += 1
    return {
        "identity": "z^3-z^2+4/27 = (z-2/3)^2*(z+1/3)",
        "coefficients_in_ascending_order": list(map(rational, actual)),
        "parameter_substitution_checks": parameter_checks,
        "minimum_for_z_nonnegative": "-4/27 at z=2/3",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "verification")
    args = parser.parse_args()
    start = time.monotonic()
    data = json.loads((ROOT / "data" / "H.json").read_text())
    graph_report = verify_source_graph(data)
    kernels = make_kernels()
    motifs = make_motifs()
    cubic_report = verify_cubic(kernels, motifs)
    incidence_report = verify_incidence_formula(data, kernels)
    algebra_report = verify_barrier_algebra()
    report = {
        "status": "PASS", "arithmetic": "exact integers and fractions.Fraction",
        "python_version": sys.version.split()[0],
        "source": data["source"], "source_graph": graph_report,
        "cubic_checks": cubic_report, "incidence_density_checks": incidence_report,
        "barrier_algebra": algebra_report,
        "elapsed_seconds": round(time.monotonic() - start, 3),
        "not_verified_by_this_program": [
            "The source's claimed finite Sidorenko counterexample or its proof.",
            "The continuum inequalities for arbitrary measurable graphons.",
            "The graphon large-deviation principle or infinite-size limits.",
            "The phase transition, metastability, or parallel-tempering theorem.",
            "Novelty or priority in the mathematical literature.",
        ],
    }
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "verification_report.json").write_text(json.dumps(report, indent=2) + "\n")
    counts = cubic_report["counts"]
    log = "\n".join([
        "PASS: exact finite verification completed.",
        f"Python {report['python_version']}; standard library only; exact rational arithmetic.",
        f"Pinned source commit: {data['source']['commit']}",
        "H: 35 vertices, 66 edges, connected, bipartite (13+22), girth 4.",
        f"Point degrees in label order: {graph_report['point_degrees_in_label_order']}",
        "Degree histogram: 22 vertices of degree 3, 3 of degree 4, 6 of degree 5, 4 of degree 6.",
        "The 33 point pairs each occur in exactly two source triples.",
        f"Cubic inequality: {len(kernels)} kernels x {len(motifs)} motifs = {counts['all_cases']} cases.",
        f"Deficit signs: {counts['positive_deficit_cases']} positive, {counts['zero_deficit_cases']} zero, {counts['negative_deficit_cases']} negative.",
        "Every positive-deficit case satisfied delta^2*(1-p)^6 <= variance^3 exactly.",
        "Named triangle/balanced-bipartite case: delta=1/8, variance=1/4; 1/4096 <= 1/64.",
        f"Face-integration formula: {incidence_report['direct_versus_reduced_checks']} direct-enumeration comparisons.",
        "Full H: five exact two-type evaluations; four checked against closed formulas.",
        "Barrier factorization checked by exact polynomial multiplication; 16 rational parameter substitutions.",
        f"Elapsed seconds: {report['elapsed_seconds']}",
        "", "Scope limits:",
        *["- " + item for item in report["not_verified_by_this_program"]],
        "", "See verification_report.json for detailed counts and exact rational examples.",
    ]) + "\n"
    (args.output / "verification.log").write_text(log)
    print(log, end="")


if __name__ == "__main__":
    main()
