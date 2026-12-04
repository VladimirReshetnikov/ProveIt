"""Independent exact checks for RangeInverse; standard library only.

Run: python3 code/verify.py
Writes verification/verification.json and verification/verification.txt.
The checks validate algebra, singularity routing, and persistence. They
do not validate the asymptotic complexity of an imported fast backend.
"""

from __future__ import annotations

import itertools
import json
from dataclasses import asdict
from pathlib import Path
import random
import time

from rangeinverse import DenseInverseBackend, RangeInverse, SingularMatrixError


HERE = Path(__file__).resolve().parent
OUT = HERE.parent / "verification"
TOTALS = {
    "matrices_initialized": 0,
    "updates_attempted": 0,
    "updates_accepted": 0,
    "updates_rejected_singular": 0,
    "no_op_identity_checks": 0,
    "inverse_entry_checks": 0,
    "inverse_rectangle_checks": 0,
    "determinant_checks": 0,
    "old_version_checks": 0,
    "backend_intermediate_checks": 0,
    "max_backend_updates_per_rectangle": 0,
    "max_inverse_panel_reads_per_rectangle": 0,
    "max_candidate_values_tested": 0,
    "hypothetical_queries_checked": 0,
    "hypothetical_singular_endpoints": 0,
}


def reference_inverse_and_det(a, p):
    """Independent Gaussian elimination, never using adapter/backend code."""
    n = len(a)
    left = [[a[i][j] % p for j in range(n)] for i in range(n)]
    right = [[int(i == j) for j in range(n)] for i in range(n)]
    det = 1
    for j in range(n):
        pivot = j
        while pivot < n and left[pivot][j] == 0:
            pivot += 1
        if pivot == n:
            return None, 0
        if pivot != j:
            left[pivot], left[j] = left[j], left[pivot]
            right[pivot], right[j] = right[j], right[pivot]
            det = -det
        value = left[j][j]
        det = det * value % p
        inv_value = pow(value, p - 2, p)
        for col in range(n):
            left[j][col] = left[j][col] * inv_value % p
            right[j][col] = right[j][col] * inv_value % p
        for row in range(n):
            if row == j:
                continue
            coefficient = left[row][j]
            for col in range(n):
                left[row][col] = (left[row][col] - coefficient * left[j][col]) % p
                right[row][col] = (right[row][col] - coefficient * right[j][col]) % p
    return tuple(map(tuple, right)), det % p


def matrix_product(a, b, p):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(len(b))) % p
                       for j in range(len(b[0])))
                 for i in range(len(a)))


def reference_transform(a, p):
    n = len(a)
    d = tuple(tuple(int(i == j) - int(i == j + 1) for j in range(n))
              for i in range(n))
    dt = tuple(zip(*d))
    return matrix_product(matrix_product(d, a, p), dt, p)


def add_rectangle(a, bounds, delta, p):
    lo, hi, left, right = bounds
    return tuple(tuple((a[i][j] +
                        (delta if lo <= i < hi and left <= j < right else 0)) % p
                       for j in range(len(a))) for i in range(len(a)))


def intervals(n):
    return [(left, right) for left in range(n + 1)
            for right in range(left, n + 1)]


def check_version(index, version, a, all_rectangles=False):
    inverse, determinant = reference_inverse_and_det(a, index.p)
    assert inverse is not None
    assert index.determinant(version) == determinant
    TOTALS["determinant_checks"] += 1
    assert version._root.matrix == reference_transform(a, index.p)
    for i in range(index.n):
        for j in range(index.n):
            assert index.inverse_entry(version, i, j) == inverse[i][j]
            TOTALS["inverse_entry_checks"] += 1
    if all_rectangles:
        for row_interval in intervals(index.n):
            for col_interval in intervals(index.n):
                bounds = row_interval + col_interval
                expected = sum(inverse[i][j]
                               for i in range(*row_interval)
                               for j in range(*col_interval)) % index.p
                assert index.inverse_sum(version, *bounds) == expected
                TOTALS["inverse_rectangle_checks"] += 1


class AuditedBackend(DenseInverseBackend):
    """Checks every intermediate inverse independently, including hidden roots."""

    def entry_update(self, root, i, j, delta):
        old_matrix, old_inverse, old_det = (root.matrix, root.inverse,
                                           root.determinant_value)
        result = super().entry_update(root, i, j, delta)
        inverse, determinant = reference_inverse_and_det(result.matrix, self.p)
        assert inverse is not None
        assert result.inverse == inverse
        assert result.determinant_value == determinant
        assert (root.matrix, root.inverse, root.determinant_value) == (
            old_matrix, old_inverse, old_det)
        TOTALS["backend_intermediate_checks"] += 1
        return result


def attempt(index, parent, a, bounds, delta):
    TOTALS["updates_attempted"] += 1
    expected = add_rectangle(a, bounds, delta, index.p)
    _, determinant = reference_inverse_and_det(expected, index.p)
    writes_before = index.backend.counters.entry_updates
    reads_before = index.counters.update_panel_reads
    old_payload = (parent._root.matrix, parent._root.inverse,
                   parent._root.determinant_value)
    try:
        child = index.rectangle_add(parent, *bounds, delta)
    except SingularMatrixError:
        assert determinant == 0
        assert index.backend.counters.entry_updates == writes_before
        assert (parent._root.matrix, parent._root.inverse,
                parent._root.determinant_value) == old_payload
        TOTALS["updates_rejected_singular"] += 1
        return None, None
    assert determinant != 0
    assert (parent._root.matrix, parent._root.inverse,
            parent._root.determinant_value) == old_payload
    writes = index.backend.counters.entry_updates - writes_before
    reads = index.counters.update_panel_reads - reads_before
    assert writes <= 8 and reads <= 4
    TOTALS["max_backend_updates_per_rectangle"] = max(
        TOTALS["max_backend_updates_per_rectangle"], writes)
    TOTALS["max_inverse_panel_reads_per_rectangle"] = max(
        TOTALS["max_inverse_panel_reads_per_rectangle"], reads)
    TOTALS["updates_accepted"] += 1
    empty = bounds[0] == bounds[1] or bounds[2] == bounds[3]
    if empty or delta % index.p == 0:
        assert child is parent and writes == reads == 0
        TOTALS["no_op_identity_checks"] += 1
    else:
        assert index.last_route is not None
        assert index.last_route.inverse_panel_reads == reads
        assert index.last_route.backend_updates == writes
        assert index.last_route.candidates_tested <= 17
        TOTALS["max_candidate_values_tested"] = max(
            TOTALS["max_candidate_values_tested"],
            index.last_route.candidates_tested)
    return child, expected


def singular_intermediate_example():
    for p in (17, 37, 101):
        backend = AuditedBackend(p)
        a = ((1, 1), (1, 2))
        index = RangeInverse(a, p, backend)
        TOTALS["matrices_initialized"] += 1
        # B = I, and the first naive corner update destroys invertibility.
        assert index.initial._root.matrix == ((1, 0), (0, 1))
        try:
            backend.entry_update(index.initial._root, 0, 0, -1)
        except SingularMatrixError:
            pass
        else:
            raise AssertionError("Expected a singular naive intermediate.")
        child, new_a = attempt(index, index.initial, a, (0, 1, 0, 1), -1)
        assert child is not None
        assert index.last_route.parameter == 2
        assert index.last_route.backend_updates == 8
        check_version(index, child, new_a, True)
        check_version(index, index.initial, a, True)
        TOTALS["old_version_checks"] += 1


def selected_exhaustive():
    """All 2x2 matrices on {0,1,2,-1}, all nonempty rectangles, 3 deltas."""
    p = 37
    count = 0
    for flat in itertools.product((0, 1, 2, p - 1), repeat=4):
        a = (flat[:2], flat[2:])
        inverse, _ = reference_inverse_and_det(a, p)
        if inverse is None:
            continue
        index = RangeInverse(a, p, AuditedBackend(p))
        TOTALS["matrices_initialized"] += 1
        count += 1
        ranges = [(0, 1), (0, 2), (1, 2)]
        for row_range, col_range in itertools.product(ranges, repeat=2):
            for delta in (1, 2, -1):
                child, new_a = attempt(index, index.initial, a,
                                      row_range + col_range, delta)
                if child is not None:
                    check_version(index, child, new_a, False)
        check_version(index, index.initial, a, True)
        TOTALS["old_version_checks"] += 1
    return {"field": p, "alphabet": [0, 1, 2, -1],
            "nonsingular_initial_matrices": count,
            "nonempty_rectangles_per_matrix": 9,
            "deltas_per_rectangle": 3}


def random_fork_histories():
    seed = 20261203
    rng = random.Random(seed)
    histories = []
    for p in (17, 37, 101):
        for n in range(1, 7):
            while True:
                a = tuple(tuple(rng.randrange(p) for _ in range(n))
                          for _ in range(n))
                if reference_inverse_and_det(a, p)[0] is not None:
                    break
            index = RangeInverse(a, p, AuditedBackend(p))
            TOTALS["matrices_initialized"] += 1
            versions = [(index.initial, a)]
            for step in range(100):
                parent, old_a = rng.choice(versions)
                row_bounds = sorted([rng.randrange(n + 1), rng.randrange(n + 1)])
                col_bounds = sorted([rng.randrange(n + 1), rng.randrange(n + 1)])
                bounds = tuple(row_bounds + col_bounds)
                delta = rng.choice([-p, -5, -2, -1, 0, 1, 2, 5, p])
                child, new_a = attempt(index, parent, old_a, bounds, delta)
                if child is not None:
                    versions.append((child, new_a))
                    check_version(index, child, new_a, step % 25 == 0)
                # Query arbitrary old versions after descendants and siblings.
                old, matrix = rng.choice(versions)
                check_version(index, old, matrix, False)
                TOTALS["old_version_checks"] += 1
            for old, matrix in versions:
                check_version(index, old, matrix, False)
                TOTALS["old_version_checks"] += 1
            histories.append({"field": p, "order": n,
                              "attempted_updates": 100,
                              "retained_version_handles": len(versions),
                              "backend_counters": asdict(index.backend.counters),
                              "adapter_counters": asdict(index.counters)})
    return {"seed": seed, "histories": histories}


def boundary_and_rejection_checks():
    for p in (17, 37, 101):
        a = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        index = RangeInverse(a, p, AuditedBackend(p))
        TOTALS["matrices_initialized"] += 1
        check_version(index, index.initial, a, True)
        # Full rectangles have one corner, intervals reaching n have no
        # out-of-bounds sentinel, and empty intervals return the same object.
        for bounds, delta in [((0, 3, 0, 3), 2), ((2, 3, 1, 3), -2),
                              ((0, 2, 2, 3), -1), ((0, 0, 0, 3), 5),
                              ((3, 3, 0, 3), 5), ((0, 3, 3, 3), 5),
                              ((0, 3, 0, 3), 0), ((0, 3, 0, 3), p)]:
            child, new_a = attempt(index, index.initial, a, bounds, delta)
            if child is not None:
                check_version(index, child, new_a, True)
        # Direct singular endpoint: subtract one from a diagonal entry.
        child, _ = attempt(index, index.initial, a, (1, 2, 1, 2), -1)
        assert child is None
        other = RangeInverse(a, p)
        try:
            index.determinant(other.initial)
        except ValueError:
            pass
        else:
            raise AssertionError("Foreign versions must be rejected.")
        for bounds in [(-1, 2, 0, 3), (0, 4, 0, 3), (2, 1, 0, 3)]:
            try:
                index.rectangle_add(index.initial, *bounds, 1)
            except ValueError:
                pass
            else:
                raise AssertionError("Invalid interval was accepted.")
    for matrix, p in [([], 101), ([[1, 2]], 101), ([[1]], 13), ([[1]], 39)]:
        try:
            RangeInverse(matrix, p)
        except (ValueError, TypeError):
            pass
        else:
            raise AssertionError("Invalid initialization was accepted.")


def hypothetical_checks():
    rng = random.Random(424242)
    for p in (17, 37, 101):
        for n in range(1, 6):
            a = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
            index = RangeInverse(a, p, AuditedBackend(p))
            TOTALS["matrices_initialized"] += 1
            for trial in range(80):
                if trial == 3:
                    check_version(index, index.initial, a, True)
                    while True:
                        a = tuple(tuple(rng.randrange(p) for _ in range(n))
                                  for _ in range(n))
                        if reference_inverse_and_det(a, p)[0] is not None:
                            break
                    index = RangeInverse(a, p, AuditedBackend(p))
                    TOTALS["matrices_initialized"] += 1
                if trial == 0:
                    # First intermediate is singular; combined endpoint is not.
                    edits = [(0, 1, 0, 1, -1), (0, 1, 0, 1, 2)]
                elif trial == 1:
                    # Exact cancellation, including a singular intermediate.
                    edits = [(0, 1, 0, 1, -1), (0, 1, 0, 1, 1)]
                elif trial == 2:
                    edits = [(0, 1, 0, 1, -1)]
                else:
                    edits = []
                    for _ in range(rng.randrange(6)):
                        rows = sorted([rng.randrange(n + 1), rng.randrange(n + 1)])
                        cols = sorted([rng.randrange(n + 1), rng.randrange(n + 1)])
                        edits.append(tuple(rows + cols + [rng.randrange(-3, 4)]))
                expected = a
                for edit in edits:
                    expected = add_rectangle(expected, edit[:4], edit[4], p)
                inverse, determinant = reference_inverse_and_det(expected, p)
                rows = sorted([rng.randrange(n + 1), rng.randrange(n + 1)])
                cols = sorted([rng.randrange(n + 1), rng.randrange(n + 1)])
                bounds = tuple(rows + cols)
                writes = index.backend.counters.entry_update_calls
                result = index.what_if(index.initial, edits, bounds)
                assert index.backend.counters.entry_update_calls == writes
                assert result.determinant == determinant
                assert result.nonsingular == (inverse is not None)
                base_det = reference_inverse_and_det(a, p)[1]
                assert result.determinant_ratio == determinant * pow(base_det, -1, p) % p
                if inverse is None:
                    assert result.response is None
                    TOTALS["hypothetical_singular_endpoints"] += 1
                else:
                    value = sum(inverse[i][j] for i in range(*rows)
                                for j in range(*cols)) % p
                    assert result.response == value
                TOTALS["hypothetical_queries_checked"] += 1
            check_version(index, index.initial, a, True)
            TOTALS["old_version_checks"] += 1


def main():
    started = time.perf_counter()
    singular_intermediate_example()
    boundary_and_rejection_checks()
    exhaustive = selected_exhaustive()
    random_runs = random_fork_histories()
    hypothetical_checks()
    report = {
        "status": "PASS",
        "validation_scope": "Exact algebra, safe intermediate roots, endpoint rejection, and full persistence.",
        "not_validated": "The imported fast asymptotic inverse backend; this implementation uses dense O(n^2) updates.",
        "totals": TOTALS,
        "selected_exhaustive_scope": exhaustive,
        "randomized_test_generation": random_runs,
        "elapsed_seconds": round(time.perf_counter() - started, 3),
    }
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    lines = ["RangeInverse exact verification: PASS", "",
             report["validation_scope"],
             "This does not test the imported asymptotically fast backend.", ""]
    lines.extend(f"{name}: {value}" for name, value in TOTALS.items())
    lines += ["", "Exhaustive selected scope: all nonsingular 2x2 matrices",
              "with entries in {0,1,2,-1} over F_37; all nine nonempty",
              "rectangles; deltas 1,2,-1. This is not all matrices over F_37.",
              "", "Random tests: seed 20261203; F_17, F_37, F_101; orders 1..6;",
              "100 arbitrary-parent update attempts per history.",
              "", "Every hidden intermediate root was checked with an independent",
              "Gaussian inverse and determinant computation.",
              "", "The singular-naive-intermediate example selected t=2 and",
              "completed eight nonsingular backend entry additions.",
              "", "Read-only simultaneous what-if tests: seed 424242;",
              "F_17, F_37, F_101; orders 1..5; 80 queries per combination;",
              "including cancellation and singular intermediate updates."]
    (OUT / "verification.txt").write_text("\n".join(lines) + "\n")
    print(json.dumps({"status": "PASS", "totals": TOTALS,
                      "elapsed_seconds": report["elapsed_seconds"]}, indent=2))


if __name__ == "__main__":
    main()
