"""Reproduce deterministic structural counts, excluding builds and checking.

The baseline columns count the records an explicitly materialized updater
must rewrite, and the records a full selection rebuild must inspect.  They
are named comparators, not lower bounds for all possible data structures.
No timings or Python microbenchmark speedups are reported.
"""

from fractions import Fraction as F
from pathlib import Path
import csv
import json

from turnover import AllAffine, RangeAffine, Version

ROOT = Path(__file__).resolve().parents[1]


def selected_keys(values, k):
    return set(sorted(values, key=lambda key: (values[key], key))[:k])


def run_case(n, k, scenario, values, operations, touched, dense=False):
    version = Version.build(values, k)
    result = version.transaction(operations, dense_fallback=dense)
    expected = dict(values)
    for operation in operations:
        for key in expected:
            if isinstance(operation, AllAffine) or operation.lo <= key < operation.hi:
                expected[key] = operation.a * expected[key] + operation.b
    old, new = selected_keys(values, k), selected_keys(expected, k)
    assert result.version.materialize() == expected
    assert set(result.entered) == new - old
    assert set(result.exited) == old - new
    assert version.materialize() == values
    result.version.check_invariants()
    return {"n": n, "k": k, "scenario": scenario,
            "transaction_actions": len(operations), "turnover_D": len(new - old),
            "eager_item_writes": touched, "full_rebuild_records": n,
            **result.stats.to_dict()}


def main():
    rows = []
    for n in (128, 512, 2048, 8192, 32768):
        k = n // 4
        base = {i: F(i, 7) for i in range(n)}
        rows.append(run_case(n, k, "global_affine", base,
                             [AllAffine(F(5, 3), F(-7, 11))], n))
        stable = {i: F(-1000000 - i if i % 4 == 0 else 1000000 + i) for i in range(n)}
        rows.append(run_case(n, k, "half_universe_no_turnover", stable,
                             [RangeAffine(n // 3, 5 * n // 6, 1, 1)], n // 2))
        four = {i: F(0 if i % 4 == 0 else 1000) for i in range(n)}
        special = [i for i in range(n // 2, n) if i % 4 != 0][:4]
        for i in special:
            four[i] = F(1)
        rows.append(run_case(n, k, "half_universe_four_changes", four,
                             [RangeAffine(n // 2, n, 1, -2)], n // 2))
        cancel = {i: F(i >= n // 2) for i in range(n)}
        rows.append(run_case(n, n // 2, "cancelled_transaction", cancel,
                             [RangeAffine(n // 2, n, 1, -2),
                              RangeAffine(n // 2, n, 1, 2)], n))
        if n <= 8192:
            operations = [RangeAffine(n // 2, n, 1, -2)]
            rows.append(run_case(n, n // 2, "dense_sparse_repair", cancel,
                                 operations, n // 2))
            rows.append(run_case(n, n // 2, "dense_adaptive_repair", cancel,
                                 operations, n // 2, dense=True))
    results = ROOT / "results"
    results.mkdir(exist_ok=True)
    with (results / "operation_counts.csv").open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    summary = {
        "cases": len(rows), "all_oracle_checks_passed": True,
        "sizes": sorted({row["n"] for row in rows}),
        "scenarios": sorted({row["scenario"] for row in rows}),
        "method": "Exact rational inputs; operation counters exclude initialization, output enumeration and verification.",
        "comparators": "Eager rewrite of every affected record; full selection rebuild. These do not represent all competing data structures.",
        "scope": "Finite structural measurements, not asymptotic proofs, wall-clock speedups, or priority claims.",
    }
    (results / "experiment_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    for row in rows:
        if row["n"] in (8192, 32768):
            print(json.dumps(row))


if __name__ == "__main__":
    main()
