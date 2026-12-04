#!/usr/bin/env python3
"""Reproducible structural-work experiments, not wall-clock speed claims."""

from __future__ import annotations

from dataclasses import asdict
from fractions import Fraction as F
from pathlib import Path
import csv
import json
import platform

from cohortcut import CohortCut, Stats

ROOT = Path(__file__).resolve().parents[1]


def record(n, k, width, result, stats, **more):
    return dict(n=n, k=k, cohort_width=width, replacements=len(result.entered),
                **asdict(stats), **more)


def main():
    results = ROOT / "results"
    results.mkdir(exist_ok=True)
    stable, recourse, replay = [], [], []
    for power in range(8, 18):
        n = 1 << power
        k = n // 2
        # Selected and unselected records alternate in the key order.
        scores = tuple(F(i + 1, n + 1) if i % 2 == 0 else F(100 + i)
                       for i in range(n))
        version = CohortCut.from_scores(scores, k)
        lo, hi = n // 4 + 1, 3 * n // 4 - 1
        stats = Stats()
        answer = version.affine(lo, hi, F(101, 100), stats=stats)
        assert not answer.entered and not answer.left
        assert answer.version.selected_ids() == tuple(range(0, n, 2))
        stable.append(record(n, k, hi - lo, answer, stats,
                             scalar_entries_touched=hi - lo))
        global_stats = Stats()
        global_answer = version.affine(0, n, F(7, 3), F(11), global_stats)
        assert global_stats.allocations == 1 and global_stats.visits == 1
        assert not global_answer.entered and not global_answer.left
    # The same n/2-record cohort is transformed in every experiment.
    # Exactly K of its previously unselected scores cross the cutoff.
    n = 1 << 14
    k = n // 2
    for K in [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192]:
        scores = tuple(range(1, k + 1)) + (n,) * K + (n**4,) * (k - K)
        version = CohortCut.from_scores(scores, k)
        stats = Stats()
        answer = version.affine(k, n, F(1, 10 * n), stats=stats)
        assert len(answer.entered) == len(answer.left) == stats.exchanges == K
        assert set(answer.entered) == set(range(k, k + K))
        assert set(answer.left) == set(range(k - K, k))
        recourse.append(record(n, k, k, answer, stats,
                               predicted_replacements=K))
    # Replaying an expensive action from an old version is charged honestly
    # on every branch. No one-time amortization credit is reused.
    n, k, K = 4096, 2048, 128
    base = CohortCut.from_scores(tuple(range(1, k + 1)) +
                                (n,) * K + (n**4,) * (k - K), k)
    old_members = base.selected_ids()
    branches = []
    for branch in range(16):
        stats = Stats()
        answer = base.affine(k, n, F(1, 10 * n), stats=stats)
        branches.append(answer.version)
        assert stats.exchanges == K
        replay.append(record(n, k, k, answer, stats, branch=branch))
    assert base.selected_ids() == old_members
    assert len({(r["visits"], r["allocations"], r["exchanges"]) for r in replay}) == 1
    data = dict(python=platform.python_version(),
                interpretation="Counts of tree-node visits and node allocations; not elapsed-time speedups.",
                stable=stable, recourse=recourse, replay=replay)
    (results / "probes.json").write_text(json.dumps(data, indent=2) + "\n")
    for name, rows in [("stable", stable), ("recourse", recourse), ("replay", replay)]:
        with (results / f"{name}.csv").open("w", newline="") as out:
            writer = csv.DictWriter(out, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
    print(json.dumps(dict(stable_largest=stable[-1], recourse_largest=recourse[-1],
                          replay_per_branch=replay[0]), indent=2))


if __name__ == "__main__":
    main()
