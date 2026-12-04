"""Independent exact checks and structural operation counts for PatchFold.

Run with Python 3.10+; only the standard library is used.  The arithmetic
checks use ordered 2-by-2 matrices modulo 1009, including zero and singular
matrices.  The oracle is a materialized array and a simple left-to-right
fold, independent of AVL annotation and disjoint sparse table logic.

The counts are measurements of this executable path specialization.  They
are not measurements of the full-tree PatchForest simulator or any imported
asymptotically fast matrix algorithm.
"""

from __future__ import annotations

import argparse
import csv
import json
import random
import time
from pathlib import Path

from patchfold import PatchFold, Version

P = 1009
IDENTITY = (1, 0, 0, 1)
ZERO = (0, 0, 0, 0)
SINGULAR = (1, 2, 2, 4)
UPPER = (1, 1, 0, 1)
LOWER = (1, 0, 1, 1)
MATRIX_CHECKS = 0
STRUCTURE_CHECKS = 0


def multiply(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return (
        (a[0] * b[0] + a[1] * b[2]) % P,
        (a[0] * b[1] + a[1] * b[3]) % P,
        (a[2] * b[0] + a[3] * b[2]) % P,
        (a[2] * b[1] + a[3] * b[3]) % P,
    )


def direct_fold(values, left=0, right=None):
    if right is None:
        right = len(values)
    result = IDENTITY
    for i in range(left, right):
        result = multiply(result, values[i])
    return result


def matrix(rng: random.Random):
    special = (ZERO, SINGULAR, IDENTITY, UPPER, LOWER, (0, 1, 0, 0))
    if rng.randrange(3) != 0:
        return rng.choice(special)
    return tuple(rng.randrange(P) for _ in range(4))


def assert_value(actual, expected):
    global MATRIX_CHECKS
    MATRIX_CHECKS += 1
    assert actual == expected, (actual, expected)


def check_version(index, version, expected, rng, all_ranges=False):
    assert index.materialize(version) == expected
    actual_support = [(i, x) for i, x in enumerate(expected) if x != index.baseline[i]]
    assert list(index.patches(version)) == actual_support
    assert version.support_size == len(actual_support)
    assert_value(index.fold(version), direct_fold(expected))
    if all_ranges:
        intervals = [(a, b) for a in range(index.n + 1) for b in range(a, index.n + 1)]
    else:
        intervals = []
        for _ in range(4):
            a = rng.randrange(index.n + 1)
            b = rng.randrange(a, index.n + 1)
            intervals.append((a, b))
    for a, b in intervals:
        allocations = index.counters.node_allocations
        assert_value(index.range_fold(version, a, b), direct_fold(expected, a, b))
        assert index.counters.node_allocations == allocations, "range reads must not allocate AVL nodes"


def check_structure(index, version):
    """Check balance and summaries by independently expanding each subtree."""
    global STRUCTURE_CHECKS
    STRUCTURE_CHECKS += 1

    def visit(node):
        if node is None:
            return [], 0
        left, hl = visit(node.left)
        right, hr = visit(node.right)
        items = left + [(node.key, node.value)] + right
        keys = [i for i, _ in items]
        assert keys == sorted(set(keys))
        assert abs(hl - hr) <= 1, (node.key, hl, hr)
        assert node.height == 1 + max(hl, hr)
        assert node.size == len(items)
        assert (node.first, node.last) == (keys[0], keys[-1])
        values = list(index.baseline[node.first:node.last + 1])
        for key, value in items:
            assert value != index.baseline[key]
            values[key - node.first] = value
        assert_value(node.aggregate, direct_fold(values))
        return items, node.height

    items, height = visit(version._root)
    assert len(items) == version.support_size
    assert height == version.height
    # A deliberately loose deterministic AVL height envelope.
    assert height <= 2 * (version.support_size + 2).bit_length()


def baseline_checks(rng):
    count = 0
    for n in range(42):
        values = [matrix(rng) for _ in range(n)]
        index = PatchFold(values, multiply, IDENTITY)
        for a in range(n + 1):
            for b in range(a, n + 1):
                assert_value(index.baseline_fold(a, b), direct_fold(values, a, b))
                count += 1
        check_version(index, index.empty(), values, rng)
    return count


def small_exhaustive_checks(rng):
    # All 3**6 edit patterns, reached through genuinely branching parents.
    n = 6
    baseline = [UPPER, SINGULAR, LOWER, IDENTITY, ZERO, UPPER]
    index = PatchFold(baseline, multiply, IDENTITY)
    states = [(index.empty(), list(baseline))]
    for position in range(n):
        next_states = []
        for parent, old in states:
            for value in (baseline[position], UPPER, LOWER):
                version = index.set(parent, position, value)
                expected = old.copy()
                expected[position] = value
                check_version(index, version, expected, rng, all_ranges=True)
                check_structure(index, version)
                next_states.append((version, expected))
        states = next_states
    # All intervals, both restoration and mixed-version overwrite, including
    # source cells at baseline (which must erase destination edits).
    trials = 0
    for i in range(0, len(states), 37):
        destination, old = states[i]
        source, source_array = states[(i * 11 + 17) % len(states)]
        for a in range(n + 1):
            for b in range(a, n + 1):
                restored = index.restore_interval(destination, a, b)
                expected = old.copy()
                expected[a:b] = baseline[a:b]
                check_version(index, restored, expected, rng)
                check_structure(index, restored)
                copied = index.copy_interval(destination, source, a, b)
                expected[a:b] = source_array[a:b]
                check_version(index, copied, expected, rng)
                check_structure(index, copied)
                trials += 2
    return {"terminal_patterns": len(states), "interval_operations": trials}


def branching_checks(rng, steps=3500):
    n = 47
    baseline = [matrix(rng) for _ in range(n)]
    index = PatchFold(baseline, multiply, IDENTITY)
    versions = [index.empty()]
    arrays = [baseline.copy()]
    counts = {name: 0 for name in ("set", "restore", "restore_interval", "copy_interval", "fork")}
    for step in range(steps):
        parent_id = rng.randrange(len(versions))
        parent = versions[parent_id]
        expected = arrays[parent_id].copy()
        roll = rng.randrange(100)
        if roll < 35:
            position = rng.randrange(n)
            value = matrix(rng)
            version = index.set(parent, position, value)
            expected[position] = value
            counts["set"] += 1
        elif roll < 50:
            position = rng.randrange(n)
            # Half of reversions use set-to-base; both APIs must canonicalize.
            if rng.randrange(2):
                version = index.set(parent, position, baseline[position])
            else:
                version = index.restore(parent, position)
            expected[position] = baseline[position]
            counts["restore"] += 1
        elif roll < 68:
            a = rng.randrange(n + 1)
            b = rng.randrange(a, n + 1)
            version = index.restore_interval(parent, a, b)
            expected[a:b] = baseline[a:b]
            counts["restore_interval"] += 1
        elif roll < 92:
            source_id = rng.randrange(len(versions))
            a = rng.randrange(n + 1)
            b = rng.randrange(a, n + 1)
            version = index.copy_interval(parent, versions[source_id], a, b)
            expected[a:b] = arrays[source_id][a:b]
            counts["copy_interval"] += 1
        else:
            before = index.counters.snapshot()
            version = index.fork(parent)
            after = index.counters.snapshot()
            assert version is not parent and version._root is parent._root
            assert after["node_allocations"] == before["node_allocations"]
            assert after["monoid_operations"] == before["monoid_operations"]
            counts["fork"] += 1
        versions.append(version)
        arrays.append(expected)
        check_version(index, version, expected, rng)
        if step % 29 == 0:
            check_structure(index, version)
        # Retaining every prior handle and repeatedly querying old snapshots
        # makes accidental mutation observable.
        for _ in range(2):
            old_id = rng.randrange(len(versions))
            check_version(index, versions[old_id], arrays[old_id], rng)
    for old_id in rng.sample(range(len(versions)), 150):
        check_structure(index, versions[old_id])
        check_version(index, versions[old_id], arrays[old_id], rng)
    return {"operations": steps, "retained_versions": len(versions), "operation_mix": counts}


def rotation_and_deletion_checks(rng):
    n = 257
    baseline = [IDENTITY] * n
    index = PatchFold(baseline, multiply, IDENTITY)
    states = 0
    for order in (list(range(n)), list(reversed(range(n))), rng.sample(range(n), n)):
        version = index.empty()
        expected = baseline.copy()
        retained = []
        for position in order:
            retained.append((version, expected.copy()))
            value = UPPER if position % 2 == 0 else LOWER
            version = index.set(version, position, value)
            expected[position] = value
            check_structure(index, version)
            assert_value(index.fold(version), direct_fold(expected))
            states += 1
        for position in order[::2] + order[1::2]:
            version = index.restore(version, position)
            expected[position] = IDENTITY
            check_structure(index, version)
            assert_value(index.fold(version), direct_fold(expected))
            states += 1
        assert version.support_size == 0 and version._root is None
        for old, array in retained[::17]:
            check_version(index, old, array, rng)
    return states


def invalid_input_checks():
    index = PatchFold([IDENTITY] * 3, multiply, IDENTITY)
    other = PatchFold([IDENTITY] * 3, multiply, IDENTITY)
    v, w = index.empty(), other.empty()
    actions = [
        lambda: index.fold(w),
        lambda: index.copy_interval(v, w, 0, 2),
        lambda: index.copy_interval(w, v, 0, 2),
        lambda: index.set(v, -1, ZERO),
        lambda: index.restore(v, 3),
        lambda: index.range_fold(v, 2, 1),
        lambda: index.restore_interval(v, 0, 4),
        lambda: index.copy_interval(v, v, -1, 2),
    ]
    for action in actions:
        try:
            action()
        except (IndexError, ValueError):
            pass
        else:
            raise AssertionError("invalid request was accepted")
    return len(actions)


def operation_counts():
    """Measure support scaling, including wholesale interval changes."""
    n = 16384
    index = PatchFold([IDENTITY] * n, multiply, IDENTITY)
    rows = []
    for k in (0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096):
        destination = index.empty()
        source = index.empty()
        positions = [(i + 1) * n // (k + 1) for i in range(k)]
        for i, position in enumerate(positions):
            destination = index.set(destination, position, UPPER if i % 2 else LOWER)
            source = index.set(source, position + 1, SINGULAR if i % 2 else (2, 0, 0, 3))
        a, b = n // 3 + 1, 2 * n // 3 - 1
        removed = sum(a <= i < b for i in positions)
        inserted = sum(a <= i + 1 < b for i in positions)
        results = {}

        def measure(name, operation):
            index.reset_counters()
            result = operation()
            results[name] = index.counters.snapshot()
            return result

        changed = measure("point_set", lambda: index.set(destination, n - 1, UPPER))
        measure("point_restore", lambda: index.restore(changed, n - 1))
        measure("range_fold", lambda: index.range_fold(destination, a, b))
        restored = measure("interval_restore", lambda: index.restore_interval(destination, a, b))
        copied = measure("interval_copy", lambda: index.copy_interval(destination, source, a, b))
        measure("fork", lambda: index.fork(destination))
        measure("full_fold", lambda: index.fold(destination))
        assert restored.support_size == k - removed
        assert copied.support_size == k - removed + inserted
        assert results["range_fold"]["node_allocations"] == 0
        assert results["fork"]["node_allocations"] == 0
        assert results["full_fold"]["monoid_operations"] == 0
        height_bound = destination.height + source.height + 3
        for name in ("point_set", "point_restore", "interval_restore", "interval_copy"):
            # A generous structural envelope, not a fitted performance claim.
            assert results[name]["node_allocations"] <= 30 * height_bound
        # Verify the large interval transformations independently too.
        expected = index.materialize(destination)
        expected[a:b] = [IDENTITY] * (b - a)
        assert_value(index.fold(restored), direct_fold(expected))
        expected[a:b] = index.materialize(source)[a:b]
        assert_value(index.fold(copied), direct_fold(expected))
        rows.append({
            "n": n, "support": k, "height": destination.height,
            "patches_in_interval": removed, "source_patches_in_interval": inserted,
            "counts": results,
        })
    return rows


def transported_transcript_counts():
    """The identical ordered logical transcript on four baseline lengths.

    Only 16 distinguished coordinates are ever edited.  Their order and all
    logical query endpoints stay fixed while baseline gaps grow.  No baseline
    preprocessing operations enter the recorded counters.
    """
    rng = random.Random(1603122026)
    transcript = []
    initial_order = [7, 3, 11, 1, 5, 9, 13, 0, 2, 4, 6, 8, 10, 12, 14, 15]
    for i, position in enumerate(initial_order):
        transcript.append({"op": "set", "parent": i, "position": position, "value": i % 2})
    names = ["set", "restore", "restore_interval", "copy_interval", "fork", "range_fold", "full_fold"]
    for _ in range(192):
        size = len(transcript) + 1
        action = {"op": rng.choice(names), "parent": rng.randrange(size)}
        if action["op"] == "set":
            action.update(position=rng.randrange(16), value=rng.randrange(4))
        elif action["op"] == "restore":
            action["position"] = rng.randrange(16)
        elif action["op"] in ("restore_interval", "copy_interval", "range_fold"):
            a = rng.randrange(17)
            b = rng.randrange(a, 17)
            action.update(left=a, right=b)
            if action["op"] == "copy_interval":
                action["source"] = rng.randrange(size)
        transcript.append(action)
    values = [UPPER, LOWER, SINGULAR, ZERO]
    rows = []
    for n in (256, 1024, 4096, 16384):
        baseline = [IDENTITY] * n
        index = PatchFold(baseline, multiply, IDENTITY)
        positions = [(i + 1) * n // 17 for i in range(16)]

        def endpoint(t):
            return 0 if t == 0 else n if t == 16 else positions[t]

        versions = [index.empty()]
        arrays = [baseline]
        peak_height = peak_support = 0
        for action in transcript:
            parent = versions[action["parent"]]
            expected = arrays[action["parent"]].copy()
            name = action["op"]
            if name == "set":
                position = positions[action["position"]]
                value = values[action["value"]]
                result = index.set(parent, position, value)
                expected[position] = value
            elif name == "restore":
                position = positions[action["position"]]
                result = index.restore(parent, position)
                expected[position] = IDENTITY
            elif name in ("restore_interval", "copy_interval", "range_fold"):
                a, b = endpoint(action["left"]), endpoint(action["right"])
                if name == "restore_interval":
                    result = index.restore_interval(parent, a, b)
                    expected[a:b] = baseline[a:b]
                elif name == "copy_interval":
                    source = action["source"]
                    result = index.copy_interval(parent, versions[source], a, b)
                    expected[a:b] = arrays[source][a:b]
                else:
                    assert_value(index.range_fold(parent, a, b), direct_fold(expected, a, b))
                    result = parent
            elif name == "fork":
                result = index.fork(parent)
            else:
                assert_value(index.fold(parent), direct_fold(expected))
                result = parent
            versions.append(result)
            arrays.append(expected)
            peak_height = max(peak_height, result.height)
            peak_support = max(peak_support, result.support_size)
            # These reads/oracles do not increment any measured counter.
            assert_value(index.fold(result), direct_fold(expected))
            assert index.materialize(result) == expected
        rows.append({
            "n": n, "operations": len(transcript), "peak_support": peak_support,
            "peak_height": peak_height, "counts": index.counters.snapshot(),
        })
    assert all(row["peak_support"] == 16 for row in rows)
    assert all(row["counts"] == rows[0]["counts"] for row in rows[1:])
    return {"logical_transcript": transcript, "rows": rows}


def save_count_tables(report, directory):
    with (directory / "patchfold_support_scaling.csv").open("w", newline="", encoding="utf-8") as stream:
        fields = ["n", "support", "height", "patches_in_interval", "source_patches_in_interval", "operation",
                  "node_allocations", "node_visits", "base_queries", "monoid_operations", "joins", "splits", "range_visits"]
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        for row in report["support_scaling"]:
            for operation, counts in row["counts"].items():
                output = {key: row[key] for key in fields[:5]}
                output["operation"] = operation
                output.update({key: counts[key] for key in fields[6:]})
                writer.writerow(output)
    with (directory / "patchfold_base_scaling.csv").open("w", newline="", encoding="utf-8") as stream:
        fields = ["n", "operations", "peak_support", "peak_height", "base_queries", "monoid_operations", "node_allocations", "node_visits"]
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        for row in report["transported_transcript"]["rows"]:
            output = {key: row[key] for key in fields[:4]}
            output.update({key: row["counts"][key] for key in fields[4:]})
            writer.writerow(output)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parents[1] / "verification" / "patchfold_results.json")
    args = parser.parse_args()
    start = time.perf_counter()
    rng = random.Random(20261203)
    # The fixed examples really distinguish order and cover noninvertibility.
    assert multiply(UPPER, LOWER) != multiply(LOWER, UPPER)
    assert (SINGULAR[0] * SINGULAR[3] - SINGULAR[1] * SINGULAR[2]) % P == 0
    report = {
        "implementation": "PatchFold path specialization with persistent AVL and disjoint sparse table",
        "arithmetic": "noncommutative 2x2 matrices modulo 1009, including zero and singular matrices",
        "seed": 20261203,
        "baseline_intervals": baseline_checks(rng),
        "small_exhaustive": small_exhaustive_checks(rng),
        "branching": branching_checks(rng),
        "rotation_and_deletion_states": rotation_and_deletion_checks(rng),
        "invalid_requests_rejected": invalid_input_checks(),
        "support_scaling": operation_counts(),
        "transported_transcript": transported_transcript_counts(),
    }
    report["matrix_equalities_checked"] = MATRIX_CHECKS
    report["structural_checks"] = STRUCTURE_CHECKS
    report["status"] = "PASS"
    report["elapsed_seconds"] = round(time.perf_counter() - start, 6)
    report["scope"] = (
        "Finite exact correctness checks and structural counts for the path executable only. "
        "Not a formal proof, not a full-tree PatchForest implementation, and not a benchmark "
        "of an imported fast algebraic algorithm."
    )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    save_count_tables(report, args.output.parent)
    print(json.dumps({k: v for k, v in report.items() if k not in ("support_scaling", "transported_transcript")}, indent=2))
    print("RESULTS=" + str(args.output.resolve()))


if __name__ == "__main__":
    main()
