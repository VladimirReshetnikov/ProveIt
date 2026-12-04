"""Deterministic structural probes; these are operation counts, not timings."""
from __future__ import annotations

import csv
import json
import math
import platform
import random
from pathlib import Path

from context_rope import Rope, Stats
from jet_actions import JetActions
from semilattice_actions import SemilatticeActions


ROOT = Path(__file__).resolve().parents[1]


def counted(function):
    stats = Stats()
    result = function(stats)
    return result, stats.as_dict()


def lattice_scaling():
    policy = SemilatticeActions(min, math.inf, "minimum")
    rng = random.Random(7731)
    base_values = [rng.randrange(1, 1000000) for _ in range(16)]
    base = Rope.from_values(policy, base_values)
    rows = []
    current = base
    for power in range(4, 21):
        if power > 4:
            current = current.concat(current)
        if power < 8:
            continue
        scanned, scan = counted(lambda s: current.apply(policy.prefix(), s))
        _, reverse = counted(lambda s: scanned.reverse(s))
        _, access = counted(lambda s: scanned.get(len(scanned) // 3, s))
        parts, split = counted(lambda s: scanned.split(len(scanned) // 3, s))
        rebuilt = parts[0].concat(parts[1])
        assert rebuilt.summary == scanned.summary
        _, interval = counted(lambda s: scanned.apply_range(len(scanned) // 5,
                                   4 * len(scanned) // 5, policy.suffix(), s))
        row = {"n": len(current), "height": current.height,
               "base_distinct_nodes": current.audit()["unique_nodes"],
               "eager_prefix_combines": len(current) - 1,
               "scan_nodes": scan["new_nodes"], "scan_visits": scan["node_visits"],
               "scan_policy_calls": scan["policy_calls"],
               "scan_pushes": scan["pushes"], "reverse_nodes": reverse["new_nodes"],
               "access_visits": access["node_visits"],
               "split_visits": split["node_visits"],
               "range_visits": interval["node_visits"]}
        assert scan["new_nodes"] == 1 and scan["pushes"] == 0
        assert reverse["new_nodes"] == 1
        rows.append(row)
    # Independently execute the ordinary scan for representative finite sizes.
    for n in (256, 4096, 65536):
        values = (base_values * (n // 16))
        total = values[0]
        comparisons = 0
        for value in values[1:]:
            total = min(total, value)
            comparisons += 1
        assert comparisons == n - 1 and total == min(base_values)
    return rows


def numeric_history():
    policy = JetActions(2, modulus=1000000007)
    base = Rope.from_values(policy, [policy.element((i + 1, 0, 0)) for i in range(16)])
    for _ in range(12):
        base = base.concat(base)
    current = base
    rows = []
    milestones = {0, 1, 10, 100, 1000, 10000}
    tag01 = policy.prefix_shear(1, 0)
    tag12 = policy.prefix_shear(2, 1)
    for step in range(10001):
        if step in milestones:
            stats = Stats()
            current.get(len(current) // 3, stats)
            pending = current.root.pending
            coefficients = sum(len(poly) for row in pending.A for poly in row)
            coefficients += sum(len(row) for row in pending.p)
            rows.append({"scan_history": step, "n": len(current),
                         "tag_coefficients": coefficients,
                         "summary_coefficients": sum(map(len, current.summary.jets)),
                         "access_visits": stats.node_visits,
                         "distinct_nodes": current.audit()["unique_nodes"]})
            assert coefficients == 16
        if step < 10000:
            current, counts = counted(lambda s: current.apply(tag01 if step % 2 == 0 else tag12, s))
            assert counts["new_nodes"] == 1 and counts["pushes"] == 0
    assert base.get(25) == (10, 0, 0)
    return rows


def repeated_old_version():
    policy = JetActions(2)
    base = Rope.from_values(policy, [policy.element((i % 17, i % 5, i % 3)) for i in range(1024)])
    base = base.apply(policy.prefix_shear(1, 0)).reverse()
    traces = []
    for _ in range(200):
        _, counts = counted(lambda s: base.apply_range(111, 987, policy.prefix_shear(2, 1), s))
        traces.append(counts)
    assert all(row == traces[0] for row in traces)
    return {"replays": len(traces), "identical_costs": True, "per_replay": traces[0]}


def main():
    out = ROOT / "results"
    out.mkdir(exist_ok=True)
    lattice = lattice_scaling()
    history = numeric_history()
    replay = repeated_old_version()
    for name, rows in (("scan_scaling", lattice), ("history_scaling", history)):
        with (out / (name + ".csv")).open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
    payload = {"kind": "deterministic structural operation counts, not elapsed-time benchmarks",
               "representation": "16-element materialized tile doubled by shared catenation",
               "python": platform.python_version(), "scan_scaling": lattice,
               "history_scaling": history, "old_version_replay": replay}
    (out / "experiments.json").write_text(json.dumps(payload, indent=2) + "\n")
    print(json.dumps({"sizes": len(lattice), "last_scan": lattice[-1],
                      "history": history[-1], "old_version_replay": replay}, indent=2))


if __name__ == "__main__":
    main()
