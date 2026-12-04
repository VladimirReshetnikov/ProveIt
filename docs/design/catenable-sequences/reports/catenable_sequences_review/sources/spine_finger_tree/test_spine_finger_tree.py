"""Comprehensive persistent verification and scaling benchmark for SpineFingerTree."""

from __future__ import annotations

import random
import sys
sys.setrecursionlimit(5000)
import time
from typing import List, Tuple

from spine_finger_tree import (
    SIZE_MONOID,
    Monoid,
    SpineFingerTree,
    _FT_EMPTY,
    _ft_concat,
    _ft_push_right,
)


def test_persistent_fuzz(steps: int = 2000, seed: int = 20261203) -> None:
    sum_monoid = Monoid(
        identity=(0, 0),
        combine=lambda a, b: (a[0] + b[0], a[1] + b[1]),
        measure_elem=lambda x: (1, x),
    )
    rng = random.Random(seed)
    pool: List[Tuple[SpineFingerTree[int, Tuple[int, int]], List[int]]] = [
        (SpineFingerTree.empty(sum_monoid), []) for _ in range(14)
    ]
    snapshots = []

    for step in range(steps):
        op = rng.choices(
            ["push_l", "push_r", "pop_l", "pop_r", "concat", "fork"],
            weights=[24, 24, 17, 17, 14, 4],
        )[0]
        idx = rng.randrange(len(pool))
        t, ref = pool[idx]

        if op == "push_l":
            v = rng.randint(1, 50)
            t = t.push_left(v)
            ref = [v] + ref
        elif op == "push_r":
            v = rng.randint(1, 50)
            t = t.push_right(v)
            ref = ref + [v]
        elif op == "pop_l" and ref:
            v, t = t.pop_left()
            assert v == ref[0], f"step {step}: pop_left mismatch"
            ref = ref[1:]
        elif op == "pop_r" and ref:
            t, v = t.pop_right()
            assert v == ref[-1], f"step {step}: pop_right mismatch"
            ref = ref[:-1]
        elif op == "concat":
            idx2 = rng.randrange(len(pool))
            t2, ref2 = pool[idx2]
            if len(ref) + len(ref2) <= 1000:
                t = SpineFingerTree.concat(t, t2)
                ref = ref + ref2
        elif op == "fork":
            idx2 = rng.randrange(len(pool))
            pool[idx2] = (t, list(ref))

        pool[idx] = (t, ref)
        assert len(t) == len(ref)
        assert t.measure() == (len(ref), sum(ref))
        assert t.to_list() == ref
        if ref:
            for ci in (0, len(ref) // 3, len(ref) // 2, len(ref) - 1):
                assert t[ci] == ref[ci], f"step {step}: index {ci}"
            target = rng.randint(1, sum(ref))
            got = t.find_first(lambda m: m[1] >= target)
            acc = 0
            exp = None
            for x in ref:
                acc += x
                if acc >= target:
                    exp = x
                    break
            assert got == exp, f"step {step}: find_first mismatch"

        if step % 100 == 0:
            snapshots.append((t, list(ref)))

    # Verify all historical snapshots remain completely intact
    for s_idx, (st, sref) in enumerate(snapshots):
        assert st.to_list() == sref, f"snapshot {s_idx} corrupted"
        assert st.measure() == (len(sref), sum(sref))


def run_benchmarks() -> None:
    print("\n=== Catenation Scaling: SpineFingerTree O(log log n) vs. Hinze-Paterson O(log n) ===")
    print(f"{'log2(n1)':>8} | {'HP Concat(us)':>14} | {'Spine Concat(us)':>16} | {'Speedup':>8} | {'Equal-H(us)':>11} | {'Index(us)':>10}")
    print("-" * 86)

    hp_cur = _ft_push_right(_FT_EMPTY, 1, SIZE_MONOID)
    sp_cur = SpineFingerTree.empty(SIZE_MONOID).push_right(1)

    save_ks = {8, 16, 32, 64, 128, 256, 512, 1024}
    hp_levels = {0: hp_cur}
    sp_levels = {0: sp_cur}
    for k in range(1, 1025):
        hp_cur = _ft_concat(hp_cur, hp_cur, SIZE_MONOID)
        sp_cur = SpineFingerTree.concat(sp_cur, sp_cur)
        if k in save_ks:
            hp_levels[k] = hp_cur
            sp_levels[k] = sp_cur

    for k in (8, 16, 32, 64, 128, 256, 512):
        hp_small = hp_levels[k]
        hp_big = hp_levels[2 * k]
        sp_small = sp_levels[k]
        sp_big = sp_levels[2 * k]
        reps = 400 if k <= 128 else (150 if k == 256 else 80)

        t0 = time.perf_counter()
        for _ in range(reps):
            _ = _ft_concat(hp_small, hp_big, SIZE_MONOID)
        hp_us = (time.perf_counter() - t0) * 1e6 / reps

        t0 = time.perf_counter()
        for _ in range(reps):
            _ = SpineFingerTree.concat(sp_small, sp_big)
        sp_us = (time.perf_counter() - t0) * 1e6 / reps

        t0 = time.perf_counter()
        for _ in range(reps):
            _ = SpineFingerTree.concat(sp_small, sp_small)
        eq_us = (time.perf_counter() - t0) * 1e6 / reps

        t0 = time.perf_counter()
        for j in range(200):
            _ = sp_small[j % (1 << min(k, 20))]
        idx_us = (time.perf_counter() - t0) * 1e6 / 200

        print(
            f"{k:>8} | {hp_us:>14.1f} | {sp_us:>16.1f} | "
            f"{hp_us / sp_us:>7.2f}x | {eq_us:>11.2f} | {idx_us:>10.2f}"
        )


if __name__ == "__main__":
    test_persistent_fuzz(steps=2000, seed=20261203)
    print("[PASS] 2,000-step persistent fuzz test (push/pop/concat/measure/index/find_first/snapshots)")
    run_benchmarks()
