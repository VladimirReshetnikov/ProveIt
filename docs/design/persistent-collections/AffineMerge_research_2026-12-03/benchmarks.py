#!/usr/bin/env python3
"""Reproduce AffineMerge's structural probes and small timing observations.

Run from the package directory:
    python3 benchmarks.py

Only the Python standard library is used.  Merge measurements exclude arena
construction, operand preparation, dense verification, and output enumeration.
Counters are snapped immediately after the measured operation.  The CSV holds
merge observations; the JSON additionally holds independent branching-update
and immutable exception-dictionary-sharing probes.

The ordinary-affine-run comparison is a restriction on representation, not a
lower bound for arbitrary competing data structures.  For the anchor
    [0, 2, 0, 3, ..., 0, n/2+1]
and B=A, L=2A, R=A+1, the merged value is 1 at zero and 2*A elsewhere.
Any interval containing two distinct nonzero anchor values also contains a
zero.  Those two nonzero values force the affine line y=2*x, which cannot
represent the zero's value 1.  Thus every ordinary affine piece contains at
most one nonzero coordinate: at least n/2 pieces are required.  Consecutive
pairs [0, j] each fit an affine line, giving an upper bound of n/2 as well.
AffineMerge uses one region and one anchor-value exception for this witness.
"""

from __future__ import annotations

import argparse
import csv
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform
import random
import sys
from time import perf_counter
from typing import Any

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))
from affinemerge import Arena, Version  # noqa: E402


def anchor_values(n: int) -> list[int]:
    assert n > 0 and n % 2 == 0
    return [0 if i % 2 == 0 else i // 2 + 2 for i in range(n)]


def dense_oracle(base: list[int], left: list[int], right: list[int]
                 ) -> tuple[list[int], list[bool], int]:
    """One coordinate loop; no templates, roots, or occurrence-index code."""
    assert len(base) == len(left) == len(right)
    output: list[int] = []
    mask: list[bool] = []
    total = 0
    for b, l, r in zip(base, left, right):
        conflict = l != b and r != b and l != r
        output.append(r if l == b else l)
        mask.append(conflict)
        total += conflict
    return output, mask, total


def exception_entries(version: Version) -> int:
    return sum(len(f.template.keys) for _, _, f in version.segments())


def refinement_parameters(base: Version, left: Version, right: Version
                          ) -> tuple[int, int]:
    """Independently count the actual common regions and repeated input E.

    This preparation is outside the measured operation.  In particular, an
    exception dictionary intersecting several regions is counted repeatedly.
    """
    operands = [list(v.segments()) for v in (base, left, right)]
    cuts = sorted({0, base.arena.n} |
                  {end for items in operands for _, end, _ in items})
    cursors = [0, 0, 0]
    e = 0
    for start, end in zip(cuts, cuts[1:]):
        assert start < end
        for j, items in enumerate(operands):
            while items[cursors[j]][1] <= start:
                cursors[j] += 1
            lo, hi, f = items[cursors[j]]
            assert lo <= start < end <= hi
            e += len(f.template.keys)
    return len(cuts) - 1, e


def verify_result(result, expected: list[int], mask: list[bool], total: int,
                  rng: random.Random) -> None:
    """Dense value/count checks plus sampled exact mask order statistics."""
    assert result.version.materialize() == expected
    assert result.conflicts.total == total
    result.version.validate()
    n = len(expected)
    assert sum(p.count for p in result.conflicts.pieces) == total
    assert result.conflicts.pieces[0].start == 0
    assert result.conflicts.pieces[-1].end == n
    assert all(a.end == b.start for a, b in zip(result.conflicts.pieces,
                                               result.conflicts.pieces[1:]))
    probes = {0, n - 1, n // 2}
    probes.update(rng.randrange(n) for _ in range(8))
    for i in probes:
        assert result.conflicts.contains(i) == mask[i]
        assert result.conflicts.rank(i) == sum(mask[:i])
    assert result.conflicts.rank(0) == 0
    assert result.conflicts.rank(n) == total
    if total:
        positions = [i for i, bit in enumerate(mask) if bit]
        ranks = {0, total - 1, total // 2}
        ranks.update(rng.randrange(total) for _ in range(4))
        for k in ranks:
            assert result.conflicts.select(k) == positions[k]


def measure_merge(case: str, parameter: int, arena: Arena,
                  base: Version, left: Version, right: Version,
                  base_model: list[int], left_model: list[int],
                  right_model: list[int], preprocessing_seconds: float,
                  preparation_seconds: float, rng: random.Random,
                  ordinary_affine_runs_min: int | None = None
                  ) -> dict[str, Any]:
    p, e = refinement_parameters(base, left, right)
    arena.stats.reset()
    start = perf_counter()
    result = arena.merge(base, left, right)
    merge_seconds = perf_counter() - start
    counters = arena.stats.snapshot()
    # Do not move verification before the snapshot: its queries are charged
    # by the same arena counters but are not part of compact merge work.
    oracle_start = perf_counter()
    expected, mask, total = dense_oracle(base_model, left_model, right_model)
    oracle_seconds = perf_counter() - oracle_start
    verification_start = perf_counter()
    verify_result(result, expected, mask, total, rng)
    verification_seconds = perf_counter() - verification_start
    output_e = exception_entries(result.version)
    mask_e = sum(len(piece.keys) for piece in result.conflicts.pieces)
    assert counters["region_visits"] == p
    assert counters["value_reads"] == 0
    assert output_e <= e + p
    assert mask_e <= e + 3 * p
    row: dict[str, Any] = {
        "case": case,
        "parameter": parameter,
        "n": arena.n,
        "base_regions": base.pieces,
        "left_regions": left.pieces,
        "right_regions": right.pieces,
        "P": p,
        "E": e,
        "output_regions": result.version.pieces,
        "output_exception_entries": output_e,
        "mask_regions": len(result.conflicts.pieces),
        "mask_exception_entries": mask_e,
        "conflicts": total,
        "ordinary_affine_runs_min": ordinary_affine_runs_min,
        "dense_oracle_positions": arena.n,
        **counters,
        "preprocessing_seconds": preprocessing_seconds,
        "operand_preparation_seconds": preparation_seconds,
        "merge_seconds": merge_seconds,
        "dense_oracle_seconds": oracle_seconds,
        "verification_seconds": verification_seconds,
        "verified": True,
    }
    if case == "n_dense_affine":
        assert p == 1 and e == 0
        assert result.version.pieces == 1 and output_e == 1
        assert mask_e == 1 and total == arena.n // 2
        assert counters["exception_candidates"] == 2
        assert counters["occurrence_queries"] == 2
        assert ordinary_affine_runs_min == arena.n // 2
    elif case == "n_all_conflict":
        assert p == 1 and e == 0 and total == arena.n
        assert output_e == mask_e == 0
        assert counters["exception_candidates"] == 0
        assert counters["occurrence_queries"] == 0
        assert counters["anchor_comparisons"] == 0
    return row


def construct_partition(arena: Arena, model: list[int], pieces: int
                        ) -> tuple[Version, list[int]]:
    assert arena.n % pieces == 0
    width = arena.n // pieces
    version = arena.initial
    result = model.copy()
    for j in range(pieces):
        lo, hi = j * width, (j + 1) * width
        a, b = 2 + j % 3, j % 2
        version = version.affine(lo, hi, a, b)
        result[lo:hi] = [a * x + b for x in result[lo:hi]]
    assert version.pieces == pieces
    return version, result


def branching_probes(arena: Arena, original: list[int],
                     rng: random.Random) -> list[dict[str, Any]]:
    """Reuse each old root for 64 independent edits; no single-path credit."""
    rows: list[dict[str, Any]] = []
    for pieces in (1, 4, 16, 64, 256):
        version, model = construct_partition(arena, original, pieces)
        version = version.affine(0, arena.n, 3, 5)
        model = [3 * x + 5 for x in model]
        old_root = version.root
        height = version.root.height
        records: list[dict[str, int]] = []
        seconds: list[float] = []
        retained: list[Version] = []
        for trial in range(64):
            if trial < 16:
                lo, hi, a, b = arena.n // 3, 2 * arena.n // 3, 2, 1
            else:
                lo = rng.randrange(arena.n)
                hi = rng.randrange(lo + 1, arena.n + 1)
                a, b = rng.choice((-2, -1, 2, 3)), rng.randrange(-4, 5)
            arena.stats.reset()
            start = perf_counter()
            child = version.affine(lo, hi, a, b)
            seconds.append(perf_counter() - start)
            counters = arena.stats.snapshot()
            records.append(counters)
            expected = model.copy()
            expected[lo:hi] = [a * x + b for x in expected[lo:hi]]
            assert child.materialize() == expected
            child.validate()
            assert version.root is old_root
            assert counters["region_visits"] == 0
            assert counters["exception_candidates"] == 0
            assert counters["occurrence_queries"] == 0
            assert counters["value_reads"] == 0
            retained.append(child)
        assert all(record == records[0] for record in records[:16])
        assert version.materialize() == model
        version.validate()
        maximum_nodes = max(record["nodes_created"] for record in records)
        # This is an empirical probe with recorded maxima, not a derived
        # universal implementation constant for the asymptotic theorem.
        rows.append({
            "n": arena.n,
            "input_regions": pieces,
            "input_height": height,
            "independent_branches_retained": len(retained),
            "identical_old_root_repetitions": 16,
            "identical_repetition_counters": records[0],
            "minimum_nodes_created": min(r["nodes_created"] for r in records),
            "maximum_nodes_created": maximum_nodes,
            "maximum_nodes_per_height_plus_one": maximum_nodes / (height + 1),
            "maximum_splits": max(r["splits"] for r in records),
            "maximum_joins": max(r["joins"] for r in records),
            "total_update_seconds": sum(seconds),
            "maximum_update_seconds": max(seconds),
            "persistence_verified": True,
            "all_outputs_verified": True,
        })
    return rows


def dictionary_sharing_probe(version: Version, model: list[int]
                             ) -> dict[str, Any]:
    assert version.pieces == 1 and version.root.function is not None
    template = version.root.function.template
    arena = version.arena
    lo, hi = 17, arena.n - 15
    arena.stats.reset()
    start = perf_counter()
    changed = version.affine(lo, hi, 2, 3)
    seconds = perf_counter() - start
    counters = arena.stats.snapshot()
    segments = list(changed.segments())
    assert len(segments) == 3
    assert all(f.template is template for _, _, f in segments)
    assert counters["region_visits"] == counters["exception_candidates"] == 0
    assert counters["occurrence_queries"] == counters["value_reads"] == 0
    expected = model.copy()
    expected[lo:hi] = [2 * x + 3 for x in expected[lo:hi]]
    assert changed.materialize() == expected
    assert version.materialize() == model
    changed.validate()
    return {
        "n": arena.n,
        "input_exception_entries": len(template.keys),
        "input_regions": 1,
        "output_regions": changed.pieces,
        "shared_identical_template_on_every_output_leaf": True,
        "new_exception_dictionary_objects": 0,
        "operation_seconds": seconds,
        "counters": counters,
        "persistence_verified": True,
    }


def run(seed: int) -> dict[str, Any]:
    rng = random.Random(seed)
    rows: list[dict[str, Any]] = []
    n_values = [2 ** exponent for exponent in (8, 10, 12, 14, 16, 18)]
    for n in n_values:
        values = anchor_values(n)
        start = perf_counter()
        arena = Arena(values)
        preprocessing = perf_counter() - start
        base = arena.initial
        start = perf_counter()
        left, right = base.affine(0, n, 2, 0), base.affine(0, n, 1, 1)
        left_model, right_model = [2 * x for x in values], [x + 1 for x in values]
        preparation = perf_counter() - start
        rows.append(measure_merge(
            "n_dense_affine", n, arena, base, left, right,
            values, left_model, right_model, preprocessing, preparation,
            rng, ordinary_affine_runs_min=n // 2))
        start = perf_counter()
        left, right = base.affine(0, n, 1, 1), base.affine(0, n, 1, 2)
        left_model, right_model = [x + 1 for x in values], [x + 2 for x in values]
        preparation = perf_counter() - start
        rows.append(measure_merge(
            "n_all_conflict", n, arena, base, left, right,
            values, left_model, right_model, preprocessing, preparation, rng))
        print(f"Verified n={n}: affine witness and all-conflict witness", flush=True)

    values = anchor_values(4096)
    start = perf_counter()
    arena = Arena(values)
    preprocessing = perf_counter() - start
    base = arena.initial
    for pieces in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        start = perf_counter()
        left, left_model = construct_partition(arena, values, pieces)
        right = base.affine(0, arena.n, 1, 1)
        right_model = [x + 1 for x in values]
        preparation = perf_counter() - start
        row = measure_merge(
            "P_scaling", pieces, arena, base, left, right,
            values, left_model, right_model, preprocessing, preparation, rng)
        assert row["P"] == pieces and row["E"] == 0
        assert row["conflicts"] == arena.n // 2
        rows.append(row)
    print("Verified P scaling through 256 common regions", flush=True)

    left, left_model = base, values.copy()
    inserted = 0
    for exceptions in (0, 1, 2, 4, 8, 16, 32, 64):
        start = perf_counter()
        while inserted < exceptions:
            key = inserted + 2
            left = left.guarded_affine(0, arena.n, key, 1, 0, replacement=-key)
            left_model = [-key if x == key else x for x in left_model]
            inserted += 1
        right = base.affine(0, arena.n, 1, 1)
        right_model = [x + 1 for x in values]
        preparation = perf_counter() - start
        row = measure_merge(
            "E_scaling", exceptions, arena, base, left, right,
            values, left_model, right_model, preprocessing, preparation, rng)
        assert row["P"] == 1 and row["E"] == exceptions
        assert row["output_exception_entries"] == exceptions
        assert row["mask_exception_entries"] == exceptions
        assert row["conflicts"] == exceptions
        rows.append(row)
    sharing = dictionary_sharing_probe(left, left_model)
    print("Verified E scaling through 64 exceptions and dictionary sharing", flush=True)
    branches = branching_probes(arena, values, rng)
    print("Verified 320 retained independent branch updates", flush=True)
    return {"merge_rows": rows,
            "branch_update_probes": branches,
            "exception_dictionary_sharing_probe": sharing}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=ROOT / "artifacts")
    parser.add_argument("--seed", type=int, default=20261203)
    args = parser.parse_args()
    began = perf_counter()
    result = run(args.seed)
    result["metadata"] = {
        "recorded_at_utc": datetime.now(timezone.utc).isoformat(),
        "seed": args.seed,
        "command": "python3 benchmarks.py --seed " + str(args.seed),
        "python": sys.version,
        "implementation": platform.python_implementation(),
        "platform": platform.platform(),
        "machine": platform.machine(),
        "source_sha256": hashlib.sha256((ROOT / "src" / "affinemerge.py").read_bytes()).hexdigest(),
        "benchmark_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "total_execution_seconds": perf_counter() - began,
        "timing_repetitions": 1,
        "timing_scope": "Single-run illustrative observations; no statistical speedup claim.",
        "preprocessing_scope": "Arena construction only. It is reused by multiple rows and must not be summed across those rows.",
        "preparation_scope": "Operand construction and independent integer model preparation; E-scaling preparation is incremental.",
        "merge_scope": "Only arena.merge; includes compact result and conflict-index construction. Excludes preprocessing, operand preparation, verification and conflict enumeration.",
        "dense_oracle_scope": "One direct integer-coordinate scan producing a full result list and conflict-bit list. Its materialized output is intentionally different from the compact result.",
        "counter_scope": {
            "nodes_created": "New immutable value-tree nodes; not all Python allocations or conflict-mask records.",
            "region_visits": "Local merge/guard compiler invocations; measured merge rows contain only merge invocations.",
            "exception_candidates": "Deduplicated exceptional/root candidate values visited per region.",
            "occurrence_queries": "Calls to the immutable anchor occurrence-count routine.",
            "anchor_comparisons": "Binary-search loop comparisons in the anchor value and position arrays; excludes final equality checks and arithmetic.",
            "value_reads": "Version.get invocations; materialization is a separate, excluded verification step.",
        },
        "ordinary_affine_run_minimum": {
            "witness": "Anchor [0,2,0,3,...], B=A, L=2A, R=A+1.",
            "value": "Exactly n/2 for n even.",
            "proof": "Every interval with two distinct nonzero anchor values also contains zero. The two nonzeros force y=2x, incompatible with the merged value 1 at zero. Each piece therefore covers at most one of n/2 nonzeros. Consecutive pairs [0,j] admit one affine line, attaining n/2.",
            "scope": "Minimum for ordinary contiguous affine pieces relative to the same anchor, without value exceptions; not a lower bound for arbitrary data structures.",
        },
        "verification": "Every measured merge checked by independent materialized scalar semantics; every branch update checked against its integer-array oracle; retained inputs verified unchanged.",
    }
    args.output_dir.mkdir(parents=True, exist_ok=True)
    rows = result["merge_rows"]
    csv_path = args.output_dir / "benchmark.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    json_path = args.output_dir / "benchmark.json"
    json_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"Saved {len(rows)} verified merge rows to {csv_path}")
    print(f"Saved branch/sharing probes and metadata to {json_path}")


if __name__ == "__main__":
    main()
