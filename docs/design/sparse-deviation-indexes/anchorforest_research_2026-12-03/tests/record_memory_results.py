#!/usr/bin/env python3
"""Run the memory-adapter checks and save reproducible live-size evidence."""

from __future__ import annotations

import io
import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE/"src"))
from persistent_memory import MAX_RECORD_WORDS, Memory
from test_persistent_memory import PersistentMemoryTests


def main() -> None:
    log = io.StringIO()
    result = unittest.TextTestRunner(stream=log, verbosity=2).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(PersistentMemoryTests))
    if not result.wasSuccessful():
        print(log.getvalue())
        raise SystemExit(1)
    full = Memory()
    for i in range(2048):
        full, _ = full.allocate((i,))
    small = full
    for address in range(1, 2048):
        small = small.retire(address)
    history, anchor = Memory().allocate((777,))
    maximum_height = 0; maximum_allocate_nodes = 0; maximum_retire_nodes = 0
    for i in range(4096):
        history, address = history.allocate((anchor, i))
        maximum_height = max(maximum_height, history.height)
        maximum_allocate_nodes = max(maximum_allocate_nodes, history.last_stats.allocated_avl_nodes)
        history = history.retire(address)
        maximum_retire_nodes = max(maximum_retire_nodes, history.last_stats.allocated_avl_nodes)
    ancestor = Memory()
    for i in range(128):
        ancestor, _ = ancestor.allocate((i,))
    addresses = set(); max_branch_nodes = 0; branches = []
    for i in range(250):
        branch, address = ancestor.allocate((i, 17))
        addresses.add(address)
        max_branch_nodes = max(max_branch_nodes, branch.last_stats.allocated_avl_nodes)
        branches.append(branch)
    assert all(branch.read(128) == (i, 17) for i, branch in enumerate(branches))
    payload = {
        "scope": "Generic persistent live-record memory adapter; no top-tree integration or measured top-tree latency.",
        "max_record_words": MAX_RECORD_WORDS,
        "tests": {"run": result.testsRun, "failures": len(result.failures),
                  "errors": len(result.errors), "successful": result.wasSuccessful()},
        "retirement_after_peak": {
            "historical_allocations": full.next_address,
            "peak_live_records": full.alive_count, "peak_map_height": full.height,
            "final_live_records": small.alive_count, "final_map_height": small.height,
            "final_lookup_probes": small.read_with_stats(0).probes,
            "old_snapshot_live_records": full.alive_count,
        },
        "fixed_live_support": {
            "allocate_retire_cycles": 4096,
            "final_next_address": history.next_address,
            "final_live_records": history.alive_count, "final_map_height": history.height,
            "maximum_transient_map_height": maximum_height,
            "maximum_allocate_avl_nodes": maximum_allocate_nodes,
            "maximum_retire_avl_nodes": maximum_retire_nodes,
        },
        "repeated_branch": {
            "branches": len(branches), "ancestor_live_records": ancestor.alive_count,
            "ancestor_map_height": ancestor.height,
            "numeric_addresses_allocated": sorted(addresses),
            "maximum_allocate_avl_nodes": max_branch_nodes,
            "all_branch_records_distinct_and_correct": True,
        },
    }
    output = HERE/"results"/"persistent_memory_results.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(payload, indent=2)+"\n", encoding="utf-8")
    (output.parent/"persistent_memory_test_log.txt").write_text(log.getvalue(), encoding="utf-8")
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
