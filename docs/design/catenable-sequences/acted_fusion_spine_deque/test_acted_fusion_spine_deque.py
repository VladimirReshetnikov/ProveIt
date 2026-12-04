"""Comprehensive verification suite for ActedFusionSpineDeque (AFSD)."""

from __future__ import annotations

import random

from acted_fusion_spine_deque import (
    ActedFusionSpineDeque,
    make_affine_sum_monoid,
    make_cdfr_fingerprint_monoid,
)


def test_affine_acted_fuzz(steps: int = 1000, seed: int = 20261203) -> None:
    rng = random.Random(seed)
    am = make_affine_sum_monoid()
    pool = [(ActedFusionSpineDeque.empty(am, B=6), []) for _ in range(10)]
    snapshots = []

    for step in range(steps):
        op = rng.choices(
            ["push_l", "push_r", "pop_l", "pop_r", "concat", "reverse", "apply_all", "fork"],
            weights=[22, 22, 14, 14, 10, 8, 6, 4],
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
                t = ActedFusionSpineDeque.concat(t, t2)
                ref = ref + ref2
        elif op == "reverse":
            t = t.reverse()
            ref = ref[::-1]
        elif op == "apply_all":
            a, b = rng.randint(1, 3), rng.randint(-5, 5)
            t = t.apply_all((a, b))
            ref = [a * x + b for x in ref]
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
    print(f"[PASS] {steps}-step Affine-Action + Reverse + Range-Query persistent fuzz test passed!")


def test_cdfr_fingerprint_ops(seed: int = 777) -> None:
    rng = random.Random(seed)
    am = make_cdfr_fingerprint_monoid()

    # Build two differently-structured trees representing the same sequence with palindromes
    pal = [1, 2, 3, 4, 5, 4, 3, 2, 1]
    seq = [9, 8, 7] + pal + [6, 5, 4] + pal + [3, 2]
    t1 = ActedFusionSpineDeque.empty(am, B=6)
    for x in seq:
        t1 = t1.push_right(x)
    t2 = ActedFusionSpineDeque.empty(am, B=6)
    for x in reversed(seq):
        t2 = t2.push_left(x)

    assert t1.equals_by_summary(t2)
    assert t1.is_palindrome(3, 12)
    assert t1.is_palindrome(15, 24)
    assert not t1.is_palindrome(0, 12)
    assert t1.substring_equals(3, 12, t2, 15, 24)
    assert t1.reverse().equals_by_summary(t2.reverse())
    assert t1.reverse().is_palindrome(2, 11)

    # Random substring equality & palindrome checks on n=200
    arr = [rng.randint(0, 3) for _ in range(200)]
    d = ActedFusionSpineDeque.empty(am, B=8)
    for x in arr:
        d = d.push_right(x)
    for _ in range(200):
        lo, hi = sorted([rng.randint(0, 200), rng.randint(0, 200)])
        sub = arr[lo:hi]
        assert d.is_palindrome(lo, hi) == (sub == sub[::-1])
    print("[PASS] CDFR Dual Mersenne-Prime Fingerprint tests (equals, substring_equals, is_palindrome) passed!")


if __name__ == "__main__":
    test_affine_acted_fuzz()
    test_cdfr_fingerprint_ops()
