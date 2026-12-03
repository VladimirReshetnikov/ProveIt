"""Entrywise validation of the contraction-tree kernel, independently of its gates."""

from collections import Counter
from itertools import product
import json
import random

from tree_index import Arithmetic, TreeIndex


def flatten(table):
    return tuple(value for row in table for value in row)


def random_table(rng, q, capped):
    values = (0, 0, 0, 1, 1, 2, 3) if capped else (-2, -1, 0, 1, 1, 2, 3)
    return tuple(tuple(rng.choice(values) for _ in range(q)) for _ in range(q))


def joint_table(q, unaries, edges, terminals, reduce, constant=1):
    """Enumerate the defining joint sum using exact integers; reduce only at the end."""
    vertices = list(unaries)
    number = {v: i for i, v in enumerate(vertices)}
    labeled_edges = [(number[u], number[v], table) for u, v, table in edges]
    observed = [number[v] for v in terminals]
    out = Counter()
    for assignment in product(range(q), repeat=len(vertices)):
        weight = constant
        for v, spin in zip(vertices, assignment):
            weight *= unaries[v][spin]
        for u, v, table in labeled_edges:
            weight *= table[assignment[u]][assignment[v]]
        out[tuple(assignment[i] for i in observed)] += weight
    return {key: reduce(value) for key, value in out.items()}


def matrix_from_flat(t, q):
    return tuple(t[i:i+q] for i in range(0, q*q, q))


def check_kernel(index, version, unaries, edges, terminals, extras, counts):
    q, reduce = index.q, index.arithmetic.reduce
    # Duplicate terminal labels in the request do not create extra variables.
    unique = tuple(dict.fromkeys(terminals))
    kernel = index.kernel(version, terminals)
    keys = set(kernel.unaries)
    r = len(unique)
    if not set(unique) <= keys or len(keys) > max(r, 2*r - 2):
        raise AssertionError(("wrong terminal or junction set", unique, keys))
    if len(kernel.edges) != max(0, len(keys) - 1):
        raise AssertionError(("not a kernel tree", unique, kernel))
    reduced_edges = [(u, v, matrix_from_flat(t, q)) for u, v, t in kernel.edges]
    full = dict(enumerate(unaries))
    expected = joint_table(q, full, edges, unique, reduce)
    got = joint_table(q, kernel.unaries, reduced_edges, unique, reduce, kernel.scalar)
    if expected != got:
        raise AssertionError(("conditional tensor", q, unique, expected, got))
    counts["kernel_constructions"] += 1
    counts["conditional_entries"] += len(got)
    if index.arithmetic.cap is not None:
        counts["saturated_entries"] += sum(x == index.arithmetic.cap for x in got.values())
        counts["zero_entries_in_capped_tests"] += sum(x == 0 for x in got.values())

    a = joint_table(q, full, [*edges, *extras], (), reduce)[()]
    b = joint_table(q, kernel.unaries, [*reduced_edges, *extras], (), reduce, kernel.scalar)[()]
    if a != b:
        raise AssertionError(("overlay", q, unique, extras, a, b))
    counts["weighted_overlay_comparisons"] += 1
    flat_extras = [(u, v, flatten(t)) for u, v, t in extras]
    if index.query(version, flat_extras) != a:
        raise AssertionError(("public query", q, terminals, a))
    counts["public_query_comparisons"] += 1
    if terminals:
        v, w = terminals[0], terminals[-1]
        evidence = [(v, tuple(int(i != 0) for i in range(q))),
                    (v, (1,) * q),
                    (w, tuple(i + 2 for i in range(q)))]
        changed = dict(full)
        for i, vector in evidence:
            changed[i] = tuple(x * y for x, y in zip(changed[i], vector))
        correct = joint_table(q, changed, [*edges, *extras], (), reduce)[()]
        if index.query(version, flat_extras, evidence) != correct:
            raise AssertionError(("public weighted evidence", q, terminals, correct))
        counts["public_evidence_comparisons"] += 1


def run_models(rng, counts):
    cases = [
        (2, Arithmetic(modulus=2)), (2, Arithmetic(modulus=12)),
        (3, Arithmetic(modulus=97)), (3, Arithmetic()),
        (3, Arithmetic(cap=7)), (2, Arithmetic(cap=1)),
    ]
    shapes = [
        [],
        [(1, 0), (1, 2), (3, 2), (4, 3)],
        [(1, 0), (0, 2), (3, 0)],
        [(0, 2), (3, 0), (2, 4), (5, 2), (1, 3), (3, 6)],
    ]
    for q, arithmetic in cases:
        capped = arithmetic.cap is not None
        for shape in shapes:
            n = len(shape) + 1
            unary = [random_table(rng, q, capped)[0] for _ in range(n)]
            edges = [(u, v, random_table(rng, q, capped)) for u, v in shape]
            index = TreeIndex(q, unary, [(u, v, flatten(t)) for u, v, t in edges], arithmetic)
            versions = [(index.base, unary, edges)]
            counts["models"] += 1
            for step, parent_id in enumerate((0, 0, 1, 1, 2)):
                old_version, old_unaries, old_edges = versions[parent_id]
                new_unaries = old_unaries.copy()
                new_edges = old_edges.copy()
                if n == 1 or step % 2 == 0:
                    vertex = rng.randrange(n)
                    vector = random_table(rng, q, capped)[0]
                    new_unaries[vertex] = vector
                    child = index.set_vertex(old_version, vertex, vector)
                else:
                    edge = rng.randrange(n - 1)
                    u, v, _ = edges[edge]
                    table = random_table(rng, q, capped)
                    new_edges[edge] = (u, v, table)
                    child = index.set_edge(old_version, edge, flatten(table))
                versions.append((child, new_unaries, new_edges))
                counts["branching_updates"] += 1

            for base_id in (0, 2):
                old_version, old_unary, old_edges = versions[base_id]
                if index.batch(old_version) is not old_version:
                    raise AssertionError("empty batch should preserve the version handle")
                changes_u = [(v, random_table(rng, q, capped)[0]) for v in range(n)]
                # The repeated factor assignment at position 0 must use the final entry.
                changes_u.append((0, random_table(rng, q, capped)[0]))
                new_unary, new_edges = old_unary.copy(), old_edges.copy()
                for v, vector in changes_u:
                    new_unary[v] = vector
                changes_e = []
                for edge_id in [*range(n - 1), *([0] if n > 1 else [])]:
                    u, v, old = new_edges[edge_id]
                    table = random_table(rng, q, capped)
                    new_edges[edge_id] = (u, v, table)
                    changes_e.append((edge_id, flatten(table)))
                version = index.batch(old_version, changes_u, changes_e)
                versions.append((version, new_unary, new_edges))
                counts["mixed_batch_updates"] += 1

            # Older versions are used after every descendant has been constructed.
            for version, us, es in reversed(versions):
                a = rng.randrange(n)
                subset = rng.sample(range(n), min(n, 3))
                for marks in [[], [a, a], [*subset, subset[-1]]]:
                    extra = []
                    if marks:
                        u, v = marks[0], marks[-1]
                        extra = [(u, v, random_table(rng, q, capped)),
                                 (v, u, random_table(rng, q, capped)),
                                 (v, v, random_table(rng, q, capped))]
                    check_kernel(index, version, us, es, marks, extra, counts)


def saturation_reversal(counts):
    # A temporally saturated prefix cannot suppress a later zero constraint.
    q, cap = 3, 2
    arithmetic = Arithmetic(cap=cap)
    unary = [(5, 0, 1), (2, 4, 1), (1, 1, 1)]
    identity = tuple(tuple(int(i == j) for j in range(q)) for i in range(q))
    edges = [(0, 1, identity), (1, 2, identity)]
    index = TreeIndex(q, unary, [(u, v, flatten(t)) for u, v, t in edges], arithmetic)
    # Keep only state 2. The first-state branch was already saturated and contributes zero.
    only_last = tuple(tuple(int(i == j == 2) for j in range(q)) for i in range(q))
    extras = [(2, 2, only_last)]
    check_kernel(index, index.base, unary, edges, [2], extras, counts)
    kernel = index.kernel(index.base, [2])
    if kernel.unaries[2] != (2, 0, 1):
        raise AssertionError(("expected capped one-site conditional", kernel.unaries[2]))


if __name__ == "__main__":
    seed = 19274431
    counts = Counter()
    run_models(random.Random(seed), counts)
    saturation_reversal(counts)
    print(json.dumps({"seed": seed, **dict(sorted(counts.items()))}, indent=2))
