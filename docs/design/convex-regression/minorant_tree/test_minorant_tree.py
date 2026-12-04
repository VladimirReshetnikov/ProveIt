"""Comprehensive verification and benchmark suite for MinorantTree."""

from __future__ import annotations

import math
import random
import time
from fractions import Fraction
from typing import Dict, List, Tuple

from minorant_tree import MinorantTree, reference_pava


def assert_exact_match(
    tree: MinorantTree[int], state: Dict[int, Tuple[Fraction, Fraction]], ctx: str
) -> None:
    items = sorted((k, w, y) for k, (w, y) in state.items())
    ref_blocks, ref_sse = reference_pava(items)
    assert len(tree) == len(items), f"{ctx}: size mismatch"
    assert tree.block_count() == len(ref_blocks), f"{ctx}: block count mismatch"
    assert tree.blocks() == ref_blocks, f"{ctx}: blocks mismatch"
    assert tree.sse() == ref_sse, f"{ctx}: SSE mismatch"
    if items:
        assert tree.min_fitted() == ref_blocks[0].value
        assert tree.max_fitted() == ref_blocks[-1].value
        ref_vals = []
        for b in ref_blocks:
            ref_vals.extend([b.value] * (b.end_rank - b.start_rank))
        for r in (0, len(items) // 2, len(items) - 1):
            assert tree.fitted_at_rank(r) == ref_vals[r]
            assert tree.fitted_at_key(items[r][0]) == ref_vals[r]


def test_adversarial_shapes() -> None:
    """Test strictly increasing, strictly decreasing, constant, sawtooth, and V-shaped inputs."""
    n = 64
    patterns = {
        "strictly_increasing": [(i, Fraction(1), Fraction(i)) for i in range(n)],
        "strictly_decreasing": [(i, Fraction(1), Fraction(n - i)) for i in range(n)],
        "constant_collinear": [(i, Fraction(1 + (i % 3)), Fraction(7, 2)) for i in range(n)],
        "sawtooth": [(i, Fraction(1 + (i % 4)), Fraction((i % 5) - 2)) for i in range(n)],
        "v_shape": [(i, Fraction(1), Fraction(abs(i - n // 2))) for i in range(n)],
        "inverted_v": [(i, Fraction(1), Fraction(-abs(i - n // 2))) for i in range(n)],
    }
    for name, items in patterns.items():
        t = MinorantTree.from_sorted(items)
        state = {k: (w, y) for k, w, y in items}
        assert_exact_match(t, state, name)
        # Apply global affine and subrange queries
        t2 = t.transform_all(Fraction(3, 2), Fraction(-5, 4), Fraction(2, 3))
        state2 = {k: (w * Fraction(2, 3), y * Fraction(3, 2) - Fraction(5, 4)) for k, (w, y) in state.items()}
        assert_exact_match(t2, state2, f"{name}_global_aff")
        # Original version remains unchanged
        assert_exact_match(t, state, f"{name}_persistence")
        # Subrange check
        sub = t2.subrange_model(10, 45)
        sub_state = {k: v for k, v in state2.items() if 10 <= k <= 45}
        assert_exact_match(sub, sub_state, f"{name}_subrange")


def test_randomized_exact_fuzz(steps: int = 600, seed: int = 42) -> None:
    rng = random.Random(seed)
    state: Dict[int, Tuple[Fraction, Fraction]] = {}
    tree: MinorantTree[int] = MinorantTree.empty()
    snapshots: List[Tuple[MinorantTree[int], Dict[int, Tuple[Fraction, Fraction]]]] = []

    for step in range(steps):
        op = rng.choices(
            ["upsert", "delete", "global_aff", "range_aff", "subrange", "split_concat", "rollback"],
            weights=[35, 12, 10, 15, 12, 8, 8],
        )[0]
        if op == "upsert":
            k = rng.randint(0, 50)
            w = Fraction(rng.randint(1, 5), rng.randint(1, 3))
            y = Fraction(rng.randint(-5, 5), rng.randint(1, 2))
            tree = tree.upsert(k, w, y)
            state[k] = (w, y)
        elif op == "delete" and state:
            k = rng.choice(list(state.keys()))
            tree = tree.delete(k)
            del state[k]
        elif op == "global_aff":
            a = Fraction(rng.randint(1, 4), rng.randint(1, 2))
            b = Fraction(rng.randint(-3, 3), 2)
            c = Fraction(rng.randint(1, 4), 2)
            tree = tree.transform_all(a, b, c)
            state = {k: (c * w, a * y + b) for k, (w, y) in state.items()}
        elif op == "range_aff":
            k1, k2 = sorted([rng.randint(0, 50), rng.randint(0, 50)])
            a = Fraction(rng.randint(1, 3), 2)
            b = Fraction(rng.randint(-2, 2), 2)
            c = Fraction(rng.randint(1, 3), 2)
            tree = tree.transform_range(k1, k2, a, b, c)
            state = {
                k: ((c * w, a * y + b) if k1 <= k <= k2 else (w, y))
                for k, (w, y) in state.items()
            }
        elif op == "subrange":
            k1, k2 = sorted([rng.randint(0, 50), rng.randint(0, 50)])
            sub = tree.subrange_model(k1, k2)
            assert_exact_match(sub, {k: v for k, v in state.items() if k1 <= k <= k2}, f"fuzz_{step}_sub")
        elif op == "split_concat":
            k = rng.randint(0, 51)
            l, r = tree.split_by_key(k)
            assert_exact_match(l, {kk: v for kk, v in state.items() if kk < k}, f"fuzz_{step}_splitL")
            assert_exact_match(r, {kk: v for kk, v in state.items() if kk >= k}, f"fuzz_{step}_splitR")
            tree = MinorantTree.concat(l, r)
        elif op == "rollback" and snapshots:
            old_t, old_s = rng.choice(snapshots)
            assert_exact_match(old_t, old_s, f"fuzz_{step}_rollback")
            tree, state = old_t, dict(old_s)

        assert_exact_match(tree, state, f"fuzz_{step}_{op}")
        if step % 25 == 0:
            snapshots.append((tree, dict(state)))

    for idx, (ht, hs) in enumerate(snapshots):
        assert_exact_match(ht, hs, f"final_snapshot_{idx}")


def test_float_calibration_accuracy() -> None:
    """Verify floating-point accuracy on n=2000 noisy sigmoid calibration data."""
    rng = random.Random(12345)
    n = 2000
    items = []
    for i in range(n):
        score = -4.0 + 8.0 * (i / (n - 1))
        prob = 1.0 / (1.0 + math.exp(-score))
        y = 1.0 if rng.random() < prob else 0.0
        w = 0.5 + rng.random()
        items.append((score, w, y))

    tree = MinorantTree.from_sorted(items)
    ref_blocks, ref_sse = reference_pava(items)
    assert math.isclose(tree.sse(), ref_sse, rel_tol=1e-9, abs_tol=1e-9)
    assert tree.block_count() == len(ref_blocks)

    got_vals = tree.fitted_values()
    ref_vals = []
    for b in ref_blocks:
        ref_vals.extend([b.value] * (b.end_rank - b.start_rank))
    max_err = max(abs(a - b) for a, b in zip(got_vals, ref_vals))
    assert max_err < 1e-11, f"max_err={max_err}"


def run_benchmarks() -> None:
    """Compare MinorantTree vs O(n) PAVA on dynamic updates and subrange queries."""
    print("\n=== Empirical Scaling Benchmark (MinorantTree vs. O(n) PAVA) ===")
    print(f"{'n':>8} | {'Build(ms)':>10} | {'Upsert(us)':>11} | {'PAVA(us)':>10} | {'Speedup':>8} | {'Subrange(us)':>12} | {'Query(us)':>10} | {'Blocks m':>8}")
    print("-" * 96)
    rng = random.Random(999)
    for n in [256, 1024, 4096, 16384, 65536]:
        # Noisy monotone data (realistic calibration / trend workload)
        items = [(i, 1.0, (i / n) + rng.gauss(0.0, 0.25)) for i in range(n)]
        t0 = time.perf_counter()
        tree = MinorantTree.from_sorted(items)
        build_ms = (time.perf_counter() - t0) * 1e3

        # Dynamic point updates
        num_ops = 200 if n <= 16384 else 100
        upd_keys = [rng.randrange(n) for _ in range(num_ops)]
        upd_ys = [rng.random() for _ in range(num_ops)]
        cur = tree
        t0 = time.perf_counter()
        for k, y in zip(upd_keys, upd_ys):
            cur = cur.upsert(k, 1.0, y)
        upsert_us = (time.perf_counter() - t0) * 1e6 / num_ops

        # Reference O(n) PAVA rebuild per update
        pava_runs = 40 if n <= 4096 else (15 if n == 16384 else 5)
        t0 = time.perf_counter()
        for r in range(pava_runs):
            items[upd_keys[r]] = (upd_keys[r], 1.0, upd_ys[r])
            reference_pava(items)
        pava_us = (time.perf_counter() - t0) * 1e6 / pava_runs

        # Exact subrange isotonic regression queries on [n/4, 3n/4]
        sub_ops = 100
        t0 = time.perf_counter()
        for _ in range(sub_ops):
            lo = rng.randrange(0, n // 2)
            hi = lo + n // 2
            sub = tree.subrange_model(lo, hi)
            _ = sub.sse()
        sub_us = (time.perf_counter() - t0) * 1e6 / sub_ops

        # Point + threshold queries
        q_ops = 1000
        t0 = time.perf_counter()
        for j in range(q_ops):
            _ = tree.fitted_at_key(j % n)
            _ = tree.threshold_key(0.5)
        query_us = (time.perf_counter() - t0) * 1e6 / (2 * q_ops)

        speedup = pava_us / upsert_us
        print(
            f"{n:>8} | {build_ms:>10.2f} | {upsert_us:>11.1f} | {pava_us:>10.1f} | "
            f"{speedup:>7.2f}x | {sub_us:>12.1f} | {query_us:>10.2f} | {tree.block_count():>8}"
        )


if __name__ == "__main__":
    test_adversarial_shapes()
    print("[PASS] Adversarial shape tests (increasing, decreasing, constant, sawtooth, V, inverted-V)")
    test_randomized_exact_fuzz(steps=600, seed=42)
    print("[PASS] 600-step exact rational (Fraction) fuzz + persistence test")
    test_float_calibration_accuracy()
    print("[PASS] Floating-point calibration accuracy test (n=2000, max_err < 1e-11)")
    run_benchmarks()
