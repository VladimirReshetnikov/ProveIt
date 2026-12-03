"""Reproduce the paper's example, matching-overlay reduction and scaling data."""
import csv
from itertools import product
from pathlib import Path

from tree_index import TreeIndex, Arithmetic
from block_backend import BlockStats

FREE = (1, 1, 1, 1)
EQ = (1, 0, 0, 1)
HARD_CORE = (1, 1, 1, 0)


def path_model(n, edges, modulus=97):
    return TreeIndex(2, [(1, 1)] * n,
                     [(i, i + 1, edge) for i, edge in enumerate(edges)],
                     Arithmetic(modulus=modulus))


def six_sites():
    tree = path_model(6, [HARD_CORE] * 5)
    overlay = [(0, 5, HARD_CORE)]
    edited = tree.set_vertex(tree.base, 2, (1, 0))
    counts = (tree.query(tree.base), tree.query(tree.base, overlay),
              tree.query(tree.base, overlay, [(0, (0, 1))]),
              tree.query(edited, overlay), tree.query(tree.base, overlay))
    assert counts == (21, 18, 5, 13, 18)
    return counts


def cubic_matching(n, graph_edges):
    """One port per incident edge. Each triple of path spins represents one vertex."""
    model = path_model(3*n, [FREE if i % 3 == 2 else EQ for i in range(3*n-1)])
    next_port = [3*v for v in range(n)]
    overlay = []
    for a, b in graph_edges:
        overlay.append((next_port[a], next_port[b], HARD_CORE))
        next_port[a] += 1
        next_port[b] += 1
    assert next_port == [3*(v+1) for v in range(n)]
    count = model.query(model.base, overlay)
    brute = sum(all(not (assignment[a] and assignment[b]) for a, b in graph_edges)
                for assignment in product(range(2), repeat=n))
    assert count == brute % 97
    return count


def scaling():
    rows = []
    for power in range(5, 14):
        n = 2**power
        model = path_model(n, [HARD_CORE] * (n - 1))
        marks = (0, n//3, 2*n//3, n-1)
        kernel = model.kernel(model.base, marks)
        overlay = [(marks[0], marks[2], HARD_CORE), (marks[1], marks[3], HARD_CORE)]
        stats = BlockStats()
        value = model.query(model.base, overlay, stats=stats)
        row = (n, model.rounds, len(model.gates), kernel.opened, kernel.frontier,
               len(kernel.unaries), stats.max_block_rank, value)
        rows.append(row)
    return rows


def write_scaling(path):
    labels = ("vertices", "rounds", "total_gates_including_leaves", "opened_internal_gates",
              "frontier_factors", "kernel_vertices", "max_block_cycle_rank", "answer_mod_97")
    with path.open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(labels)
        writer.writerows(scaling())


if __name__ == "__main__":
    print("path counts:", six_sites())
    k4 = [(i, j) for i in range(4) for j in range(i+1, 4)]
    k33 = [(a, b) for a in range(3) for b in range(3, 6)]
    print("matching overlays, K4 and K3,3:", cubic_matching(4, k4), cubic_matching(6, k33))
    write_scaling(Path(__file__).with_name("operation_counts.csv"))
