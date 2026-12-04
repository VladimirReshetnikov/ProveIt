"""Comprehensive verification and height/routing benchmark for FusionSpineDeque."""

from __future__ import annotations

import bisect
import random
import time

from fusion_spine_deque import FusionRouter, FusionSpineDeque


def test_fusion_router_swar(trials: int = 250, seed: int = 20261203) -> None:
    rng = random.Random(seed)
    total_q = 0
    for trial in range(trials):
        k = rng.randint(1, 32)
        sizes = [rng.randint(1, 1 << 50) for _ in range(k)]
        router = FusionRouter.build(sizes)
        total = router.keys[-1]
        queries = [0, total - 1]
        for s in router.keys[:-1]:
            queries.extend([s - 1, s])
        queries.extend(rng.randrange(total) for _ in range(40))
        for q in queries:
            got_j, got_off = router.route(q)
            exp_j = bisect.bisect_right(router.keys, q)
            exp_off = q - (router.keys[exp_j - 1] if exp_j > 0 else 0)
            assert (got_j, got_off) == (exp_j, exp_off), f"trial {trial}, q={q}"
            total_q += 1
    print(f"[PASS] {total_q:,} exact 64-bit SWAR FusionRouter queries matched bisect_right!")


def test_persistent_fuzz(seed: int = 999) -> None:
    rng = random.Random(seed)
    for B in (4, 8, 12):
        pool = [(FusionSpineDeque.empty(B=B), []) for _ in range(12)]
        snapshots = []
        for step in range(800):
            op = rng.choices(
                ["push_l", "push_r", "pop_l", "pop_r", "concat", "fork"],
                weights=[25, 25, 16, 16, 14, 4],
            )[0]
            idx = rng.randrange(len(pool))
            t, ref = pool[idx]
            if op == "push_l":
                v = rng.randint(1, 1000)
                t = t.push_left(v)
                ref = [v] + ref
            elif op == "push_r":
                v = rng.randint(1, 1000)
                t = t.push_right(v)
                ref = ref + [v]
            elif op == "pop_l" and ref:
                v, t = t.pop_left()
                assert v == ref[0]
                ref = ref[1:]
            elif op == "pop_r" and ref:
                t, v = t.pop_right()
                assert v == ref[-1]
                ref = ref[:-1]
            elif op == "concat":
                idx2 = rng.randrange(len(pool))
                t2, ref2 = pool[idx2]
                if len(ref) + len(ref2) <= 1500:
                    t = FusionSpineDeque.concat(t, t2)
                    ref = ref + ref2
            elif op == "fork":
                idx2 = rng.randrange(len(pool))
                pool[idx2] = (t, list(ref))
            pool[idx] = (t, ref)
            assert len(t) == len(ref)
            assert t.to_list() == ref
            if ref:
                for ci in (0, len(ref) // 3, len(ref) // 2, len(ref) - 1):
                    assert t[ci] == ref[ci]
            if step % 100 == 0:
                snapshots.append((t, list(ref)))
        for st, sref in snapshots:
            assert st.to_list() == sref
    print("[PASS] 2,400-step persistent FusionSpineDeque fuzz tests (B=4, 8, 12) passed!")


def run_benchmarks() -> None:
    print("\n=== Tree Height Scaling: FusionSpineDeque (B = 4, 8, 16, 32) vs. Binary/2-3 (log2 n) ===")
    print(f"{'log2(n)':>8} | {'B=4 h':>7} | {'B=8 h':>7} | {'B=16 h':>8} | {'B=32 h':>8} | {'Index(B=16, us)':>16}")
    print("-" * 72)
    for log_n in (16, 32, 64, 128, 256):
        hs = {}
        d16 = None
        for B in (4, 8, 16, 32):
            d = FusionSpineDeque.empty(B=B).push_right(7)
            for _ in range(log_n):
                d = FusionSpineDeque.concat(d, d)
            hs[B] = d.height()
            if B == 16:
                d16 = d
        assert d16 is not None
        rng = random.Random(log_n)
        qs = [rng.randrange(1 << min(log_n, 40)) for _ in range(200)]
        t0 = time.perf_counter()
        for q in qs:
            _ = d16[q]
        idx_us = (time.perf_counter() - t0) * 1e6 / len(qs)
        print(f"{log_n:>8} | {hs[4]:>7} | {hs[8]:>7} | {hs[16]:>8} | {hs[32]:>8} | {idx_us:>16.2f}")


if __name__ == "__main__":
    test_fusion_router_swar()
    test_persistent_fuzz()
    run_benchmarks()
