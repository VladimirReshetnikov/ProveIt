"""Comprehensive verification suite for LogLogFusionDeque (LLFD)."""

from __future__ import annotations

import random

from loglog_fusion_deque import (
    LogLogFusionDeque,
    make_affine_sum_monoid,
    make_cdfr_fingerprint_monoid,
)


def test_llfd_full_fuzz(steps: int = 1000, seed: int = 20261204) -> None:
    rng = random.Random(seed)
    am = make_affine_sum_monoid()
    # B = 4 -> max degree 2B = 8 -> every FusionRangeNode fits in a single 64-bit word!
    pool = [(LogLogFusionDeque.empty(am, B=4), []) for _ in range(10)]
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
            if len(ref) + len(ref2) <= 400:
                t = LogLogFusionDeque.concat(t, t2)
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
            assert tl.to_list() == ref[:k], f"step {step} split_at left mismatch"
            assert tr.to_list() == ref[k:], f"step {step} split_at right mismatch"
            assert tl.measure_all() == sum(ref[:k])
            assert tr.measure_all() == sum(ref[k:])
            # Keep the larger half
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
        assert len(t) == len(ref), f"step {step} len mismatch"
        assert t.measure_all() == sum(ref), f"step {step} measure_all mismatch"
        assert t.to_list() == ref, f"step {step} to_list mismatch"
        if ref:
            for ci in (0, len(ref) // 2, len(ref) - 1):
                assert t[ci] == ref[ci], f"step {step} index {ci} mismatch"
            for _ in range(3):
                lo, hi = sorted([rng.randint(0, len(ref)), rng.randint(0, len(ref))])
                assert t.query_range(lo, hi) == sum(ref[lo:hi]), f"step {step} query_range mismatch"
        if step % 100 == 0:
            snapshots.append((t, list(ref)))

    for st, sr in snapshots:
        assert st.to_list() == sr and st.measure_all() == sum(sr)
    print(f"[PASS] {steps}-step LLFD (B=4, single-u64 SWAR) persistent fuzz test (with split_at, apply_range, reverse_range) passed!")


def test_llfd_cdfr_fingerprints(seed: int = 888) -> None:
    rng = random.Random(seed)
    am = make_cdfr_fingerprint_monoid()
    arr = [rng.randint(0, 3) for _ in range(250)]
    d = LogLogFusionDeque.empty(am, B=4)
    for x in arr:
        d = d.push_right(x)
    # Apply several persistent reverse_range edits and verify palindrome & substring equality
    for _ in range(20):
        lo, hi = sorted([rng.randint(0, 250), rng.randint(0, 250)])
        d = d.reverse_range(lo, hi)
        arr = arr[:lo] + arr[lo:hi][::-1] + arr[hi:]
    assert d.to_list() == arr
    for _ in range(200):
        lo, hi = sorted([rng.randint(0, 250), rng.randint(0, 250)])
        sub = arr[lo:hi]
        assert d.is_palindrome(lo, hi) == (sub == sub[::-1])
    # Check equals_by_summary across differently built trees
    d2 = LogLogFusionDeque.empty(am, B=4)
    for x in reversed(arr):
        d2 = d2.push_left(x)
    assert d.equals_by_summary(d2)
    assert d.substring_equals(10, 80, d2, 10, 80)
    print("[PASS] LLFD CDFR Dual Mersenne-Prime Fingerprint + reverse_range tests passed!")




def test_llfd_multi_height_stress(n: int = 5000, seed: int = 12345) -> None:
    rng = random.Random(seed)
    am = make_affine_sum_monoid()
    arr = [rng.randint(-10, 10) for _ in range(n)]
    d = LogLogFusionDeque.empty(am, B=4)
    for x in arr:
        d = d.push_right(x)
    h0 = d.height()
    assert d.to_list() == arr and d.measure_all() == sum(arr)
    for _ in range(15):
        lo, hi = sorted([rng.randint(0, len(arr)), rng.randint(0, len(arr))])
        if rng.random() < 0.5:
            d = d.reverse_range(lo, hi)
            arr = arr[:lo] + arr[lo:hi][::-1] + arr[hi:]
        else:
            a, b = rng.randint(1, 2), rng.randint(-3, 3)
            d = d.apply_range(lo, hi, (a, b))
            arr = arr[:lo] + [a * x + b for x in arr[lo:hi]] + arr[hi:]
    assert d.to_list() == arr and d.measure_all() == sum(arr)
    for _ in range(50):
        i = rng.randrange(len(arr))
        assert d[i] == arr[i]
        lo, hi = sorted([rng.randint(0, len(arr)), rng.randint(0, len(arr))])
        assert d.query_range(lo, hi) == sum(arr[lo:hi])
    print(f"[PASS] Multi-height stress test (n={n}, B=4, height={h0}) passed!")

if __name__ == "__main__":
    test_llfd_full_fuzz()
    test_llfd_multi_height_stress()
    test_llfd_cdfr_fingerprints()
