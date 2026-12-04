#!/usr/bin/env python3
"""Reproduce deterministic counters and honest Python timings.

Run from any directory::

    python3 code/benchmark.py --max-power 12 --repeats 5

The workload has N+1 genuine cost knots although its terminal state is constant.
Every timed edit branches from the same retained base.  Timings are not a proof
of the asymptotic theorem and are not measurements against Durable7 itself.
"""
from __future__ import annotations

import argparse
import csv
import gc
import hashlib
import json
import platform
import random
import statistics
import sys
import time
from datetime import datetime, timezone
from fractions import Fraction as Q
from pathlib import Path

import profile_tree as profile
import saturation_tree as sat

ROOT = Path(__file__).resolve().parents[1]
SEED = 20261203


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def measured(fn):
    """Return one result and the counters that operation actually generated."""
    profile.reset_counters()
    sat.reset_stats()
    result = fn()
    return result, profile.get_counters(), sat.get_stats()


def timings(fn, repeats: int, batch: int) -> dict:
    """Retain outputs until the timer stops; exclude their destruction.

    GC is disabled only within each measured batch.  Reference-counted
    destruction of temporary nodes inside a core call is still included.
    """
    warm = fn()
    del warm
    samples = []
    for _ in range(repeats):
        enabled = gc.isenabled()
        gc.disable()
        try:
            start = time.perf_counter_ns()
            outputs = [fn() for _ in range(batch)]
            elapsed = time.perf_counter_ns() - start
        finally:
            if enabled:
                gc.enable()
        samples.append(elapsed / batch / 1e9)
        del outputs  # outside the timed interval
    return {
        "batch_size": batch,
        "samples_seconds_per_operation": samples,
        "median_seconds": statistics.median(samples),
        "minimum_seconds": min(samples),
        "maximum_seconds": max(samples),
    }


def counted_simulate(events, initial):
    state, cost, steps = Q(initial), Q(0), 0
    for event in events:
        state, increment = event.run(state)
        cost += increment
        steps += 1
    return (state, cost), steps


def one_size(n: int, repeats: int, rng: random.Random) -> tuple[dict, dict]:
    event = sat.Event(b=-1, low=0, high=n, holding=1)
    events = [event] * (n + 1)
    start = time.perf_counter()
    base, bp, bs = measured(lambda: sat.SaturationTree.from_events(events))
    build_seconds = time.perf_counter() - start
    assert len(base) == n + 1
    assert base.profile().node_count == n + 1
    original_knots = base.profile().breakpoints()
    assert [k[0] for k in original_knots] == list(map(Q, range(1, n + 2)))
    assert base._root.forward.low == base._root.forward.high == 0

    replacement = sat.Event(a=Q(3, 2), b=-1, low=0, high=n, holding=1)
    changed, up, us = measured(lambda: base.replace(0, replacement))
    changed_events = [replacement, *events[1:]]
    new_knots = changed.profile().breakpoints()
    assert [k[0] for k in new_knots] == [Q(2, 3) * k[0] for k in original_knots]
    assert changed._root.forward.low == changed._root.forward.high == 0

    x = Q(2 * (n + 1), 5) + Q(1, 7)
    answer, qp, qs = measured(lambda: changed.run(x))
    direct_answer, actual_event_steps = counted_simulate(changed_events, x)
    assert answer == direct_answer
    assert qp["new_nodes"] == 0
    assert qs["sequence_nodes"] == 0
    probes = [Q(-2), Q(0), Q(2, 3), Q(2*n, 3), Q(n+5)]
    probes.extend(Q(rng.randrange(-n, 2*n+1), rng.randrange(1, 8)) for _ in range(4))
    for initial in probes:
        assert base.run(initial) == sat.simulate(events, initial)
        assert changed.run(initial) == sat.simulate(changed_events, initial)
        assert changed.run(initial)[1] == base.run(Q(3, 2)*initial)[1]
    # Source version has survived every derivation and remains unchanged.
    assert base.profile().breakpoints() == original_knots

    update_timing = timings(lambda: base.replace(0, replacement), repeats, batch=3)
    query_timing = timings(lambda: changed.run(x), repeats, batch=100)
    replay_timing = timings(lambda: sat.simulate(changed_events, x), repeats, batch=3)
    row = {
        "capacity_n": n,
        "event_count": n + 1,
        "profile_knots": base.profile().node_count,
        "changed_profile_knots": changed.profile().node_count,
        "build_profile_nodes": bp["new_nodes"],
        "build_profile_visits": bp["node_visits"],
        "build_sequence_nodes": bs["sequence_nodes"],
        "build_summary_compositions": bs["summary_compositions"],
        "build_seconds": build_seconds,
        "update_profile_nodes": up["new_nodes"],
        "update_profile_visits": up["node_visits"],
        "update_sequence_nodes": us["sequence_nodes"],
        "update_sequence_visits": us["sequence_visits"],
        "update_summary_compositions": us["summary_compositions"],
        "update_total_visits": up["node_visits"] + us["sequence_visits"],
        "query_profile_nodes": qp["new_nodes"],
        "query_profile_visits": qp["node_visits"],
        "query_sequence_nodes": qs["sequence_nodes"],
        "query_sequence_visits": qs["sequence_visits"],
        "query_total_visits": qp["node_visits"] + qs["sequence_visits"],
        "direct_event_steps": actual_event_steps,
        "update_median_seconds": update_timing["median_seconds"],
        "query_median_seconds": query_timing["median_seconds"],
        "replay_median_seconds": replay_timing["median_seconds"],
    }
    detail = {
        "capacity_n": n,
        "query_initial_state": str(x),
        "query_terminal_state": str(answer[0]),
        "query_total_cost": str(answer[1]),
        "oracle_probe_count": len(probes) + 1,
        "first_gain": str(replacement.a),
        "update": update_timing,
        "query": query_timing,
        "direct_replay": replay_timing,
    }
    return row, detail


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-power", type=int, default=5)
    parser.add_argument("--max-power", type=int, default=12)
    parser.add_argument("--repeats", type=int, default=5)
    args = parser.parse_args()
    if not 1 <= args.min_power <= args.max_power <= 18 or args.repeats < 1:
        parser.error("require 1 <= min-power <= max-power <= 18 and repeats >= 1")
    result_dir = ROOT / "results"
    result_dir.mkdir(parents=True, exist_ok=True)
    rng = random.Random(SEED)
    rows, raw = [], []
    for power in range(args.min_power, args.max_power + 1):
        row, detail = one_size(2**power, args.repeats, rng)
        rows.append(row)
        raw.append(detail)
        print(json.dumps({k: row[k] for k in (
            "event_count", "profile_knots", "update_profile_visits",
            "update_profile_nodes", "query_total_visits", "direct_event_steps",
            "update_median_seconds", "query_median_seconds", "replay_median_seconds"
        )}), flush=True)
    with (result_dir / "complexity.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    metadata = {
        "experiment": "Persistent saturated-cost index: rich-profile first-event replacement",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version,
        "python_implementation": platform.python_implementation(),
        "platform": platform.platform(),
        "machine": platform.machine(),
        "processor": platform.processor(),
        "seed": SEED,
        "seed_purpose": "Additional exact-rational oracle probes; main workload is deterministic.",
        "powers": [args.min_power, args.max_power],
        "timing_repeats": args.repeats,
        "arithmetic": "fractions.Fraction, exact rational arithmetic",
        "workload": "N+1 copies of clip(x-1,0,N), holding coefficient 1; replace first gain by 3/2.",
        "persistence": "Every measured replacement branches from the same retained base; old and new versions are verified.",
        "counter_definitions": {
            "profile_nodes": "All profile-tree node constructions, including temporary nodes; not retained-memory size.",
            "profile_visits": "Instrumented profile node exposes, searches, and traversals inside the isolated operation.",
            "sequence_visits": "Instrumented sequence recursion calls; not a CPU-instruction count.",
            "direct_event_steps": "Actual iterations counted by an independent direct-simulation loop.",
            "update_scope": "Includes both forward and backward summaries maintained by the prototype.",
        },
        "timing_method": "perf_counter_ns; one warmup; medians of batches; GC disabled during each batch; returned outputs retained until timer stops; temporary-node destruction inside each call remains included.",
        "limitations": [
            "Instrumented Python reference implementation, not a production benchmark or a Durable7 runtime comparison.",
            "Node visits and direct event steps are different work units; plotted together as structural-work diagnostics only.",
            "Timings include exact-rational costs and Python overhead; the theorem counts arithmetic operations, not bit complexity.",
            "This deterministic family tests a rich profile and an edit shifting every knot, not every worst-case AVL shape.",
            "No elapsed-time measurement can establish an asymptotic theorem.",
        ],
        "source_sha256": {
            name: digest(Path(__file__).resolve().parent / name)
            for name in ("profile_tree.py", "saturation_tree.py", "benchmark.py")
        },
    }
    (result_dir / "benchmark.json").write_text(
        json.dumps({"metadata": metadata, "rows": rows, "raw_timings": raw}, indent=2) + "\n"
    )
    print(f"Saved {len(rows)} rows to {result_dir / 'complexity.csv'}", flush=True)


if __name__ == "__main__":
    main()
