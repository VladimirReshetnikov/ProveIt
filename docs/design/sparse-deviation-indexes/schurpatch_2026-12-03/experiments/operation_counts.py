"""Reproduce exact operation-count experiments (standard library only).

Two families are used: disjoint shortcut intervals, checked by a closed
form, and overlapping intervals, checked by dense inversion in the chord
basis. Counts instrument the actual query loops. They are not timings.
"""

from __future__ import annotations

import csv
from dataclasses import asdict
from fractions import Fraction
import json
from pathlib import Path
import platform
import random
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "tests"))
from schurpatch import ElectricalVersion, Work
from oracle import inverse, determinant


def expected_covariance(x, y, chords):
    value = Fraction(1 + min(x, y))
    for a, b in chords:
        fx = min(x, a) - min(x, b)
        fy = min(y, a) - min(y, b)
        value -= Fraction(fx * fy, 1 + b - a)
    return value


def dense_chord_covariance(x, y, chords, correction):
    fx = [min(x, a) - min(x, b) for a, b in chords]
    fy = [min(y, a) - min(y, b) for a, b in chords]
    value = Fraction(1 + min(x, y))
    reads = 0
    for i, a in enumerate(fx):
        for j, b in enumerate(fy):
            value -= a * correction[i][j] * b
            reads += 1
    return value, reads


def main():
    out = ROOT / "results"
    out.mkdir(exist_ok=True)
    ns = [256, 1024, 4096, 16384]
    qs = [1, 2, 4, 8, 16, 32]
    max_q = max(qs)
    rows = []
    checked = 0
    started = perf_counter()
    for family, n in ((family, n) for family in ("disjoint", "overlapping") for n in ns):
        initial = ElectricalVersion.from_tree(n, ((i, i + 1, 1) for i in range(n - 1)))
        version = initial
        chords = []
        permutation = list(range(1, max_q + 1))
        random.Random(8675309).shuffle(permutation)
        for q in range(1, max_q + 1):
            if family == "disjoint":
                a = (2 * q - 1) * (n - 1) // (2 * max_q + 2)
                b = (2 * q) * (n - 1) // (2 * max_q + 2)
            else:
                a = q * (n - 1) // (3 * (max_q + 1))
                b = 2 * (n - 1) // 3 + permutation[q - 1] * (n - 1) // (3 * (max_q + 1))
            chords.append((a, b))
            update_work = Work()
            version = version.with_conductance(a, b, 1, update_work)
            if q not in qs:
                continue
            interaction = [[Fraction(int(i == j) + max(0, min(b, d) - max(a, c)))
                            for j, (c, d) in enumerate(chords)]
                           for i, (a, b) in enumerate(chords)]
            correction = inverse(interaction)
            nonzero = sum(value != 0 for row in correction for value in row)
            rng = random.Random(1729 + 100 * q)  # same seed for each n
            samples = [(rng.randrange(n), rng.randrange(n)) for _ in range(24)]
            max_cov = Work()
            max_res = Work()
            for x, y in samples:
                wc, wr = Work(), Work()
                cov = version.index.covariance(x, y, wc)
                res = version.resistance(x, y, wr)
                e_cov, dense_reads = dense_chord_covariance(x, y, chords, correction)
                exx, _ = dense_chord_covariance(x, x, chords, correction)
                eyy, _ = dense_chord_covariance(y, y, chords, correction)
                e_res = exx + eyy - 2 * e_cov
                if family == "disjoint":
                    assert e_cov == expected_covariance(x, y, chords)
                assert cov == e_cov, (n, q, x, y, cov, e_cov)
                assert res == e_res, (n, q, x, y, res, e_res)
                checked += 2
                for key in asdict(wc):
                    setattr(max_cov, key, max(getattr(max_cov, key), getattr(wc, key)))
                    setattr(max_res, key, max(getattr(max_res, key), getattr(wr, key)))
            det_expected = determinant(interaction)
            assert version.spanning_tree_weight == det_expected
            checked += 1
            rows.append({
                "family": family, "n": n, "edge_deviations": q, "matrix_deviations": version.index.k,
                "core_size": version.index.core_size,
                "cov_core_reads_max": max_cov.core_reads,
                "res_core_reads_max": max_res.core_reads,
                "cov_binary_steps_max": max_cov.binary_steps,
                "res_binary_steps_max": max_res.binary_steps,
                "cov_lca_calls_max": max_cov.lca_calls,
                "res_lca_calls_max": max_res.lca_calls,
                "update_expanded_cells": update_work.expanded_cells,
                "update_updated_cells": update_work.updated_cells,
                "update_retained_cells": update_work.retained_cells,
                "woodbury_dense_entries_per_covariance": dense_reads,
                "woodbury_correction_nonzero_entries": nonzero,
            })
        # Repeated use of an OLD root must not consume a shared potential.
        assert initial.index.k == 0 and initial.resistance(0, n - 1) == n - 1
        print(f"checked {family}, n={n}, {max_q} edits; baseline unchanged", flush=True)
    path = out / "operation_counts.csv"
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    summary = {
        "arithmetic": "Python Fraction; exact rational equality",
        "python": platform.python_version(), "platform": platform.platform(),
        "seed_rule": "1729 + 100*q; 24 random pairs per (n,q)",
        "families": ["disjoint", "overlapping"],
        "n_values": ns, "q_values": qs, "rows": len(rows),
        "exact_query_and_determinant_checks": checked,
        "max_covariance_core_reads": max(r["cov_core_reads_max"] for r in rows),
        "max_resistance_core_reads": max(r["res_core_reads_max"] for r in rows),
        "elapsed_seconds_including_build_and_checks": perf_counter() - started,
        "scope": "Structural counters, not a real-world throughput comparison."
    }
    (out / "operation_counts_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
