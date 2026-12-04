"""Reproduce online operation counts for fixed edits on longer base paths.

Construction is deliberately excluded from the recorded counters.  Each
instance receives the same ordered pattern of eight changed arcs, one
distance query, eight restorations, and another distance query.  This is an
operation-count experiment, not a wall-clock benchmark or an asymptotic proof.
"""

import argparse
import csv
import json
from pathlib import Path

from path_index import Arc, PathIndex, PathStats


def run(sizes=(63, 255, 1023, 4095)):
    rows = []
    for bags in sizes:
        index = PathIndex([(i, i + 1) for i in range(bags)],
                          [Arc(i, i + 1, i, 1) for i in range(bags)])
        stats = PathStats()
        version = index.empty
        edited = [(j + 1) * bags // 9 for j in range(8)]
        for eid in edited:
            version = index.set_weight(version, eid, 2, stats)
        changed_distance = index.distance(version, 0, bags, stats)
        assert changed_distance == bags + 8
        retained = version
        for eid in edited:
            version = index.restore(version, eid, stats)
        restored_distance = index.distance(version, 0, bags, stats)
        assert restored_distance == bags
        assert version.root is None
        assert index.distance(retained, 0, bags) == bags + 8
        rows.append({
            "bags": bags,
            "vertices": bags + 1,
            "max_active_arc_deviations": 8,
            "max_dirty_bags": 8,
            "avl_visits": stats.avl_visits,
            "nodes_built": stats.nodes_built,
            "static_products": stats.static_products,
            "linkage_compositions": stats.linkage_compositions,
            "leaf_rebuilds": stats.leaf_rebuilds,
            "closure_calls": stats.matrix.closure_calls,
            "relaxations": stats.matrix.relaxations,
            "max_closure_vertices": stats.matrix.max_boundary,
            "changed_distance": changed_distance,
            "restored_distance": restored_distance,
        })
    # Finite-entry pruning inside Floyd--Warshall may change its exact inner
    # loop count with the shapes of the two precomputed sparse-table pieces.
    # The number and maximum order of closures are the stable cost measure.
    keys = ("avl_visits", "nodes_built", "static_products", "linkage_compositions",
            "leaf_rebuilds", "closure_calls", "max_closure_vertices")
    assert all(tuple(row[k] for k in keys) == tuple(rows[0][k] for k in keys)
               for row in rows)
    return {
        "experiment": "fixed_eight_edit_path_replay",
        "counts_exclude_shared_construction": True,
        "finite_arithmetic": "exact Python integers",
        "rows": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parents[1] / "results")
    parser.add_argument("--sizes", type=int, nargs="+", default=[63, 255, 1023, 4095])
    args = parser.parse_args()
    if any(n < 63 for n in args.sizes):
        parser.error("Use at least 63 bags so all benchmark gaps contain multiple steps")
    result = run(args.sizes)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "path_operation_counts.json").write_text(json.dumps(result, indent=2) + "\n")
    with (args.out / "path_operation_counts.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(result["rows"][0]))
        writer.writeheader()
        writer.writerows(result["rows"])
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
