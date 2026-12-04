#!/usr/bin/env python3
"""Reproduce online operation counts while subdividing unchanged base paths.

This measures the reference's compression and O(k)-scan backend, not the
unimplemented worst-case top-tree backend.  Preprocessing is timed separately;
all counters describe subsequent operations only.
"""

from __future__ import annotations

import argparse
import csv
import json
import sys
from dataclasses import asdict
from pathlib import Path
from time import perf_counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE/"src"))
from anchorforest import BaseTree


def run_case(scale: int) -> dict:
    if scale < 4 or scale % 2:
        raise ValueError("scales must be even and at least four")
    edges = []
    for arm in range(8):
        parent = 0
        for distance in range(1, scale+1):
            v = arm*scale+distance
            edges.append((parent, v, 1)); parent = v
    start = perf_counter()
    base = BaseTree(8*scale+1, edges)
    preprocessing_seconds = perf_counter()-start
    leaf = lambda arm: (arm+1)*scale
    mid = 2*scale+scale//2
    edits = [
        (leaf(0)-1, leaf(0), None),
        (leaf(1)-1, leaf(1), None),
        (leaf(0), leaf(4), 7),
        (leaf(1), leaf(0), -2),
        (mid, mid+1, 9),
        (leaf(1), leaf(0), 11),
        (leaf(1), leaf(0), None),
        (leaf(1)-1, leaf(1), 1),
        (leaf(0), leaf(4), None),
        (leaf(0)-1, leaf(0), 1),
        (mid, mid+1, 1),
    ]
    probes = [(leaf(1), leaf(7)), (leaf(0), leaf(4)),
              (0, leaf(2)), (leaf(3), leaf(6)), (leaf(0), leaf(1))]
    current = base.initial()
    retained = [current]
    records = []
    peak_k = 0; peak_stored = 1; peak_query = 0
    for index, (u, v, weight) in enumerate(edits):
        current = current.set_edge(u, v, weight)
        current.assert_invariants()
        retained.append(current)
        peak_k = max(peak_k, current.k)
        peak_stored = max(peak_stored, current.virtual_size)
        records.append({"kind": "update", "step": index,
                        "stats": asdict(current.last_update)})
        for a, b in probes:
            answer = current.query(a, b)
            peak_query = max(peak_query, answer.stats.skeleton_vertices)
            records.append({"kind": "query", "step": index,
                            "stats": asdict(answer.stats)})
    assert current.k == 0 and current.virtual_size == 1
    for a in range(8):
        for b in range(8):
            assert current.path_sum(leaf(a), leaf(b)) == (0 if a == b else 2*scale)
    assert retained[0].path_sum(leaf(0), leaf(7)) == 2*scale
    assert retained[1].path_sum(leaf(0), leaf(7)) is None
    totals = {name: sum(r["stats"][name] for r in records)
              for name in records[0]["stats"]}
    # skeleton_vertices is a maximum per operation, not an additive work count.
    totals.pop("skeleton_vertices")
    row = {
        "base_vertices": base.n,
        "subdivision": scale,
        "updates": len(edits),
        "queries": len(edits)*len(probes),
        "peak_live_deviations": peak_k,
        "peak_stored_virtual_vertices": peak_stored,
        "peak_query_virtual_vertices": peak_query,
        "static_rmq_cells": sum(len(row) for row in base.rmq),
        "preprocessing_seconds": round(preprocessing_seconds, 6),
        **totals,
    }
    return {"summary": row, "operations": records}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scales", type=int, nargs="+", default=[4, 32, 256, 2048, 8192])
    parser.add_argument("--output", type=Path, default=HERE/"results")
    args = parser.parse_args()
    cases = [run_case(s) for s in args.scales]
    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output/"operation_counts.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(cases[0]["summary"]))
        writer.writeheader(); writer.writerows(case["summary"] for case in cases)
    payload = {
        "description": "Exact reference operation counts; scans use temporary Python dictionaries; no top-tree backend is benchmarked.",
        "cases": cases,
    }
    (args.output/"operation_counts.json").write_text(json.dumps(payload, indent=2)+"\n", encoding="utf-8")
    print(json.dumps([case["summary"] for case in cases], indent=2))


if __name__ == "__main__":
    main()
