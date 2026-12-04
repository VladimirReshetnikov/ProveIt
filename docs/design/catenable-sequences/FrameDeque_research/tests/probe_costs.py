"""Reproducible structural-event probes for pcd.py.

Run from the package root:
    python3 tests/probe_costs.py

Writes results/operation_counts.json and results/operation_counts.csv.

These are event counts from the reference implementation, not timings.  The
sum of event counters is only a reproducible instrumentation statistic: event
categories overlap, and a counted event can perform several ring operations.
No comparison against an unimplemented finger-tree baseline is made.
"""

from __future__ import annotations

import csv
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pcd import Algebra, CDeep, Deque  # noqa: E402


SIZES = (64, 128, 256, 512, 1024, 2048)
MODULUS = 1_000_003
ACTION_PAIRS = 256
CONCAT_REPETITIONS = 128
SELFCAT_STAGES = 80
STRUCTURAL_COUNTERS = (
    "raw_allocations", "thunks_created", "thunks_forced", "thunk_attempts",
    "exposes", "deque_steps", "cat_steps",
)


def algebra() -> Algebra:
    return Algebra(degree=2, moment_degree=2, modulus=MODULUS)


def flat_moments(xs: list[int]) -> tuple[int, int, int]:
    return tuple(sum((i ** j) * x for i, x in enumerate(xs)) % MODULUS
                 for j in range(3))


def record(probe: str, n: int, public_calls: int, a: Algebra,
           **metadata: object) -> dict[str, object]:
    counters = dict(a.counters)
    total = sum(counters.values())
    return {
        "probe": probe,
        "n": n,
        "public_calls": public_calls,
        "event_sum": total,
        "event_sum_per_public_call": total / public_calls,
        "structural_steps": counters["deque_steps"] + counters["cat_steps"],
        "structural_steps_per_public_call":
            (counters["deque_steps"] + counters["cat_steps"]) / public_calls,
        **counters,
        **metadata,
    }


def build_and_drain(n: int) -> dict[str, object]:
    a = algebra()
    q = Deque.empty(a)
    a.reset_counters()
    for i in range(n):
        q = q.push_back(i)
    # A front drain exercises pending carries created at the opposite end.
    for expected in range(n):
        value, q = q.pop_front()
        assert value == expected % MODULUS
    assert q.length == 0
    assert q.moments() == (0, 0, 0)
    # Initialization and postcondition observations are outside the denominator;
    # those observations do not increment any event counters.
    return record("build_and_front_drain", n, 2 * n, a,
                  update_calls=2 * n, measured_query_calls=0,
                  root_cell_preserved="not_applicable")


def cold_actions(n: int) -> dict[str, object]:
    a = algebra()
    xs = [i % MODULUS for i in range(n)]
    q = Deque.from_iterable(xs, a)
    source = q
    source_moments = q.moments()
    cell = q._root.cell
    a.reset_counters()
    for stage in range(ACTION_PAIRS):
        q = q.apply(1, (stage, 1, -1)).reverse()
        # This oracle never examines pcd's nodes or forces a shape cell.
        xs = [(x + stage + i - i * i) % MODULUS
              for i, x in enumerate(xs)][::-1]
        assert q._root.cell is cell
    assert q.moments() == flat_moments(xs)
    assert source.moments() == source_moments
    assert all(a.counters[key] == 0 for key in STRUCTURAL_COUNTERS)
    return record("cold_global_actions", n, 2 * ACTION_PAIRS, a,
                  update_calls=2 * ACTION_PAIRS, measured_query_calls=0,
                  root_cell_preserved=True)


def retained_operand_concat(n: int) -> dict[str, object]:
    a = algebra()
    left = Deque.from_iterable(range(n // 2), a)
    right = Deque.from_iterable(range(n // 2, n), a)
    q = left.concat(right)
    assert isinstance(q._root.cell.raw, CDeep)
    original_cell = q._root.cell
    # Perform one matching concatenation before measurement.  This is explicitly
    # a warm retained-operand scenario, not evidence about cold worst-case cost.
    warmup = q.concat(q)
    assert warmup.length == 2 * n
    expected = flat_moments(list(range(n)) * 2)
    a.reset_counters()
    outputs = []
    for _ in range(CONCAT_REPETITIONS):
        joined = q.concat(q)
        assert joined.length == 2 * n
        assert joined.moments() == expected
        outputs.append(joined)
    assert q._root.cell is original_cell
    assert q.length == n
    assert len(outputs) == CONCAT_REPETITIONS
    return record("retained_deep_operand_concat", n, CONCAT_REPETITIONS, a,
                  update_calls=CONCAT_REPETITIONS, measured_query_calls=0,
                  root_cell_preserved=True,
                  warmup_concatenations=1,
                  retained_result_count=len(outputs))


def huge_selfcat() -> dict[str, object]:
    a = algebra()
    block = list(range(1, 9))
    base_moments = flat_moments(block)
    q = Deque.from_iterable(block, a)
    original = q
    a.reset_counters()
    repetitions = 1
    for _ in range(SELFCAT_STAGES):
        q = q.concat(q)
        repetitions *= 2
        assert q.length == len(block) * repetitions
        # Exact integer formulas first; reduction afterward is valid even in a
        # small-characteristic ring (no modular inverse is being presumed).
        sum_t = repetitions * (repetitions - 1) // 2
        sum_t2 = repetitions * (repetitions - 1) * (2 * repetitions - 1) // 6
        expected = (
            repetitions * base_moments[0] % MODULUS,
            (repetitions * base_moments[1]
             + 8 * sum_t * base_moments[0]) % MODULUS,
            (repetitions * base_moments[2]
             + 16 * sum_t * base_moments[1]
             + 64 * sum_t2 * base_moments[0]) % MODULUS,
        )
        assert q.moments() == expected
        assert q.peek_front() == 1
        assert q.peek_back() == 8
    assert original.length == 8
    assert original.moments() == base_moments
    return record("huge_self_concatenation", q.length, 4 * SELFCAT_STAGES, a,
                  update_calls=SELFCAT_STAGES,
                  measured_query_calls=3 * SELFCAT_STAGES,
                  root_cell_preserved="not_applicable",
                  length_reads=SELFCAT_STAGES,
                  selfcat_stages=SELFCAT_STAGES,
                  logical_length_bits=q.length.bit_length(),
                  final_moments=list(q.moments()),
                  flattened=False)


def main() -> None:
    rows: list[dict[str, object]] = []
    for n in SIZES:
        rows.append(build_and_drain(n))
        rows.append(cold_actions(n))
        rows.append(retained_operand_concat(n))
        print(f"Completed structural probes for n={n}", flush=True)
    rows.append(huge_selfcat())
    result = {
        "schema_version": 1,
        "implementation": "src/pcd.py",
        "implementation_sha256": hashlib.sha256(
            (ROOT / "src" / "pcd.py").read_bytes()).hexdigest(),
        "command": "python3 tests/probe_costs.py",
        "configuration": {
            "degree": 2,
            "moment_degree": 2,
            "modulus": MODULUS,
            "sizes": list(SIZES),
            "global_action_reverse_pairs": ACTION_PAIRS,
            "retained_concat_repetitions": CONCAT_REPETITIONS,
            "selfcat_stages": SELFCAT_STAGES,
        },
        "interpretation": [
            "Counts are measured reference-implementation events, not wallclock times.",
            "The event sum combines overlapping event categories; it is not an exact operation or ring-operation count.",
            "Fixed degree and moment degree apply to every probe.",
            "Initialization/warmup counters are reset before each measured scenario.",
            "The build/drain scenario includes every construction push and every removal.",
            "Cold actions retain exactly the same root shape cell and assert zero structural work.",
            "Retained-operand concatenation uses an actual CDeep root and one unmeasured warmup; it is not a cold worst-case benchmark.",
            "Cached length/moment assertions do not change event counts; only explicitly measured method calls enter the denominator.",
            "Huge self-concatenation uses .length and cached summaries/end peeks without flattening.",
            "These finite probes supplement the proof; they do not prove asymptotic complexity.",
            "No finger-tree implementation or runtime comparison is included.",
        ],
        "rows": rows,
    }
    out = ROOT / "results"
    out.mkdir(exist_ok=True)
    (out / "operation_counts.json").write_text(json.dumps(result, indent=2) + "\n")
    columns = list(dict.fromkeys(key for row in rows for key in row))
    with (out / "operation_counts.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=columns)
        writer.writeheader()
        writer.writerows(rows)
    print(json.dumps({"rows": len(rows), "assertions": "passed",
                      "final_logical_length": rows[-1]["n"],
                      "outputs": ["results/operation_counts.json",
                                  "results/operation_counts.csv"]}))


if __name__ == "__main__":
    main()
