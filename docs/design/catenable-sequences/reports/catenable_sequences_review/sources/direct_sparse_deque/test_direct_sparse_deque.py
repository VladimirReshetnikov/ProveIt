"""Comprehensive verification suite for DirectSparseDeque (DSD)."""

from __future__ import annotations

import random

from direct_sparse_deque import (
    DirectSparseDeque,
    make_affine_sum_monoid,
    make_cdfr_fingerprint_monoid,
)


def test_dsd_full_fuzz(steps: int = 1000, seed: int = 20261205) -> None:
    rng = random.Random(seed)
    am = make_affine_sum_monoid()
    pool = [(DirectSparseDeque.empty(am), []) for _ in range(10)]
    snapshots = []

    for step in range(steps):
        op = rng.choices(
            ["push_l", "push_r", "pop_l", "pop_r", "concat", "reverse", "apply_all", "split_at", "apply_range", "reverse_range", "fork"],
            weights=[18, 18, 12, 12, 10, 6, 6, 6, 5, 5, 2],
        )[0]
        idx = rng.randrange(len(pool))
        t, ref = pool[idx]

        if op == "push_l":
            v = rng.randint(-20, 20)
            t = t.push_left(v)
            ref = [v] + ref
        elif op == "push_r":
            v = rng.randint(-20, 20)
            t = t.push_right(v)
            ref = ref + [v]
        elif op == "pop_l" and ref:
            v, t = t.pop_left()
            assert v == ref[0], f"step {step} pop_left mismatch"
            ref = ref[1:]
        elif op == "pop_r" and ref:
            t, v = t.pop_right()
            assert v == ref[-1], f"step {step} pop_right mismatch"
            ref = ref[:-1]
        elif op == "concat":
            idx2 = rng.randrange(len(pool))
            t2, ref2 = pool[idx2]
            if len(ref) + len(ref2) <= 600:
                t = DirectSparseDeque.concat(t, t2)
                ref = ref + ref2
        elif op == "reverse":
            t = t.reverse()
            ref = ref[::-1]
        elif op == "apply_all":
            a, b = rng.randint(1, 3), rng.randint(-5, 5)
            t = t.apply_all((a, b))
            ref = [a * x + b for x in ref]
        elif op == "split_at" and ref:
            k = rng.randint(0, len(ref))
            tl, tr = t.split_at(k)
            assert tl.to_list() == ref[:k]
            assert tr.to_list() == ref[k:]
            assert tl.measure_all() == sum(ref[:k])
            assert tr.measure_all() == sum(ref[k:])
            if k >= len(ref) - k:
                t, ref = tl, ref[:k]
            else:
                t, ref = tr, ref[k:]
        elif op == "apply_range" and ref:
            lo, hi = sorted([rng.randint(0, len(ref)), rng.randint(0, len(ref))])
            a, b = rng.randint(1, 3), rng.randint(-5, 5)
            t = t.apply_range(lo, hi, (a, b))
            ref = ref[:lo] + [a * x + b for x in ref[lo:hi]] + ref[hi:]
        elif op == "reverse_range" and ref:
            lo, hi = sorted([rng.randint(0, len(ref)), rng.randint(0, len(ref))])
            t = t.reverse_range(lo, hi)
            ref = ref[:lo] + ref[lo:hi][::-1] + ref[hi:]
        elif op == "fork":
            idx2 = rng.randrange(len(pool))
            pool[idx2] = (t, list(ref))

        pool[idx] = (t, ref)
        assert len(t) == len(ref)
        assert t.measure_all() == sum(ref)
        assert t.to_list() == ref
        if ref:
            for ci in (0, len(ref) // 2, len(ref) - 1):
                assert t[ci] == ref[ci]
            for _ in range(3):
                lo, hi = sorted([rng.randint(0, len(ref)), rng.randint(0, len(ref))])
                assert t.query_range(lo, hi) == sum(ref[lo:hi])
        if step % 100 == 0:
            snapshots.append((t, list(ref)))

    for st, sr in snapshots:
        assert st.to_list() == sr and st.measure_all() == sum(sr)
    print(f"[PASS] {steps}-step DirectSparseDeque persistent fuzz test passed!")


def test_dsd_large_scale_and_cdfr(n: int = 5000, seed: int = 999) -> None:
    rng = random.Random(seed)
    am = make_cdfr_fingerprint_monoid()
    arr = [rng.randint(0, 3) for _ in range(n)]
    d = DirectSparseDeque.from_list(arr, am)
    for _ in range(25):
        lo, hi = sorted([rng.randint(0, n), rng.randint(0, n)])
        d = d.reverse_range(lo, hi)
        arr = arr[:lo] + arr[lo:hi][::-1] + arr[hi:]
    assert d.to_list() == arr
    for _ in range(300):
        lo, hi = sorted([rng.randint(0, n), rng.randint(0, n)])
        sub = arr[lo:hi]
        assert d.is_palindrome(lo, hi) == (sub == sub[::-1])
    d2 = DirectSparseDeque.from_list(arr, am)
    assert d.equals_by_summary(d2)
    assert d.substring_equals(100, 900, d2, 100, 900)
    print(f"[PASS] DirectSparseDeque n={n} (chunks={d.chunk_count()}) O(1) palindrome & substring_equals test passed!")


if __name__ == "__main__":
    test_dsd_full_fuzz()
    test_dsd_large_scale_and_cdfr()
