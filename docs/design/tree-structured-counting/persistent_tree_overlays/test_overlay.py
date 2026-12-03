"""Deterministic differential checks for the tree-overlay partition-function index."""

import itertools
import json
import random
from collections import Counter

from block_backend import contract
from overlay import SpinTree


def brute_force(unary, tree_edges, overlays, modulus):
    """Direct definition; every assignment uses matrices in their given orientation."""
    q = len(unary[0])
    total = 0
    for assignment in itertools.product(range(q), repeat=len(unary)):
        weight = 1
        for v, table in enumerate(unary):
            weight *= table[assignment[v]]
        for u, v, table in (*tree_edges, *overlays):
            weight *= table[assignment[u]][assignment[v]]
        total += weight
    return total if modulus is None else total % modulus


def random_vector(rng, q):
    # Includes zeros and signed representatives; there is no division in the index.
    return tuple(rng.randrange(-2, 6) for _ in range(q))


def random_matrix(rng, q):
    return tuple(random_vector(rng, q) for _ in range(q))


def make_index(unary, edges, modulus):
    tree = SpinTree(len(unary), [(u, v) for u, v, _ in edges],
                    unary, [table for _, _, table in edges], modulus)
    return tree, tree.base


def block_answer(kernel, extras):
    slots = {v: i for i, v in enumerate(kernel.vertices)}
    relabeled = [(slots[u], slots[v], table) for u, v, table in (*kernel.edges, *extras)]
    return contract(kernel.unaries, relabeled, modulus=kernel.modulus)


def small_cases(rng, counts):
    shapes = {
        "singleton": [],
        "single-edge": [(0, 1)],
        "chain": [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)],
        "three-leaf-star": [(0, 1), (0, 2), (0, 3)],
        "binary": [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)],
        "broom": [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5)],
    }
    # Exercise different characteristics and zero divisors.
    for q, modulus in [(2, 2), (2, 12), (2, 97), (2, None)]:
        for name, shape in shapes.items():
            n = 1 + len(shape)
            unary = [random_vector(rng, q) for _ in range(n)]
            edges = []
            for edge_id, (u, v) in enumerate(shape):
                if edge_id % 2 == 0:
                    u, v = v, u
                edges.append((u, v, random_matrix(rng, q)))
            index, base = make_index(unary, edges, modulus)
            versions = [(base, unary, edges)]
            counts["small_models"] += 1
            for step in range(7):
                # Build siblings, a grandchild, and branches from random older versions.
                parent = [0, 0, 1, 0][step] if step < 4 else rng.randrange(len(versions))
                old, old_unary, old_edges = versions[parent]
                new_unary, new_edges = old_unary.copy(), old_edges.copy()
                if step % 2 == 0 or not edges:
                    v = rng.randrange(n)
                    new_unary[v] = random_vector(rng, q)
                    new = index.set_vertex(old, v, new_unary[v])
                else:
                    edge_id = rng.randrange(len(edges))
                    u, v, _ = new_edges[edge_id]
                    matrix = random_matrix(rng, q)
                    new_edges[edge_id] = (u, v, matrix)
                    new = index.set_edge(old, edge_id, matrix)
                versions.append((new, new_unary, new_edges))
                counts["branching_updates"] += 1

            for version, (handle, unaries, tree) in enumerate(versions):
                a, b = rng.randrange(n), rng.randrange(n)
                c, d = rng.randrange(n), rng.randrange(n)
                mat = random_matrix(rng, q)
                overlay_cases = [
                    [],
                    [(a, a, random_matrix(rng, q))],
                    [(a, b, mat), (a, b, random_matrix(rng, q)),
                     (b, a, random_matrix(rng, q))],
                    [(a, b, mat), (a, c, random_matrix(rng, q)),
                     (d, b, random_matrix(rng, q))],
                    [(a, b, tuple((0,) * q for _ in range(q)))],
                ]
                if tree:
                    u, v, _ = tree[rng.randrange(len(tree))]
                    overlay_cases.append([(v, u, mat)])
                for case_id, extras in enumerate(overlay_cases):
                    expected = brute_force(unaries, tree, extras, modulus)
                    got = index.partition(handle, extras)
                    if got != expected:
                        raise AssertionError((name, q, modulus, version, case_id, expected, got))
                    terminals = {x for u, v, _ in extras for x in (u, v)}
                    kernel = index.kernel(handle, terminals)
                    if not terminals <= set(kernel.vertices):
                        raise AssertionError(("missing terminal", terminals, kernel.vertices))
                    if len(kernel.vertices) > 2 * len(terminals | {0}) - 1:
                        raise AssertionError(("oversized kernel", terminals, kernel.vertices))
                    other = block_answer(kernel, extras)
                    if other != expected:
                        raise AssertionError(("block contraction", name, case_id, expected, other))
                    counts["block_backend_comparisons"] += 1
                    counts["full_assignment_comparisons"] += 1
                    counts["individual_assignments_summed"] += q ** n
                    if expected:
                        counts["nonzero_answers_compared"] += 1


def conditional_kernel_case(rng, counts):
    """Verify the joint tensor itself, entry by entry, on several terminals."""
    n, modulus = 15, 1009
    relabel = list(range(n))
    rng.shuffle(relabel)
    edges = [(relabel[(i - 1) // 2], relabel[i], random_matrix(rng, 2))
             for i in range(1, n)]
    unaries = [random_vector(rng, 2) for _ in range(n)]
    index, base = make_index(unaries, edges, modulus)
    new_edges = edges.copy()
    u, v, old = edges[9]
    new_table = ((3, 8), (0, 7))
    new_edges[9] = (u, v, new_table)
    child = index.set_edge(base, 9, new_table)
    terminals = [relabel[i] for i in (3, 7, 9, 12, 13)]
    for handle, tree in [(child, new_edges), (base, edges)]:
        kernel = index.kernel(handle, terminals)
        joint = Counter()
        for assignment in itertools.product((0, 1), repeat=n):
            weight = 1
            for i, factor in enumerate(unaries):
                weight *= factor[assignment[i]]
            for i, j, factor in tree:
                weight *= factor[assignment[i]][assignment[j]]
            key = tuple(assignment[i] for i in terminals)
            joint[key] = (joint[key] + weight) % modulus
        for states in itertools.product((0, 1), repeat=len(terminals)):
            pins = [(i, i, ((int(s == 0), 0), (0, int(s == 1))))
                    for i, s in zip(terminals, states)]
            got = kernel.partition(pins)
            if got != joint[states] or block_answer(kernel, pins) != joint[states]:
                raise AssertionError(("conditional kernel", states, joint[states], got))
            counts["joint_tensor_entries_checked"] += 1
        counts["individual_assignments_summed"] += 2 ** n


def long_chain_case(counts):
    n, modulus = 4096, 101
    q = 2
    identity = ((1, 0), (0, 1))
    all_one = (1, 1)
    unaries = [all_one] * n
    edges = [(i, i + 1, identity) for i in range(n - 1)]
    pivot = n // 2
    index, original = make_index(unaries, edges, modulus)
    split = ((2, 5), (11, 3))
    left_weight = (8, 4)
    right_weight = (0, 9)
    branched = index.set_edge(original, pivot - 1, split)
    left = index.set_vertex(branched, 24, left_weight)
    right = index.set_vertex(branched, n - 39, right_weight)
    both = index.set_vertex(left, n - 39, right_weight)
    versions = [
        (original, identity, all_one, all_one),
        (branched, split, all_one, all_one),
        (left, split, left_weight, all_one),
        (right, split, all_one, right_weight),
        (both, split, left_weight, right_weight),
    ]
    for overlay in [[], [(n - 3, 2, ((4, 7), (0, 6)))],
                    [(n - 3, 2, ((4, 7), (0, 6))), (n - 1, n - 1, ((6, 3), (5, 9))),
                     (0, pivot, ((2, 0), (7, 4)))]]:
        for handle, bridge, wl, wr in versions:
            # Identity edges force one spin per half. This independent oracle enumerates
            # four possibilities irrespective of the length of the path.
            expected = 0
            for lspin, rspin in itertools.product(range(q), repeat=2):
                weight = wl[lspin] * bridge[lspin][rspin] * wr[rspin]
                for u, v, table in overlay:
                    su = lspin if u < pivot else rspin
                    sv = lspin if v < pivot else rspin
                    weight *= table[su][sv]
                expected = (expected + weight) % modulus
            got = index.partition(handle, overlay)
            if got != expected:
                raise AssertionError(("long path", overlay, expected, got))
            terminals = {x for u, v, _ in overlay for x in (u, v)}
            kernel = index.kernel(handle, terminals)
            if len(kernel.vertices) != len(terminals | {0}):
                raise AssertionError(("unexpected long-path kernel", kernel.vertices))
            if block_answer(kernel, overlay) != expected:
                raise AssertionError("long-path block backend mismatch")
            counts["long_path_comparisons"] += 1
    counts["long_path_vertices"] = n


def main():
    counts = Counter()
    seed = 2140353
    rng = random.Random(seed)
    small_cases(rng, counts)
    conditional_kernel_case(rng, counts)
    long_chain_case(counts)
    print(json.dumps({"seed": seed, **dict(sorted(counts.items()))}, indent=2))


if __name__ == "__main__":
    main()
