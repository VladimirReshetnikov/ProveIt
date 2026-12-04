"""Comprehensive KKT verification and scaling benchmark suite for TautTree."""

from __future__ import annotations

import math
import random
import time
from collections import deque
from fractions import Fraction
from typing import Any, Dict, List, Sequence, Tuple

from taut_tree import TautTree, verify_kkt_exact


# ============================================================================
# Reference O(n) Taut-String Funnel Solver (Davies & Kovac 2001 / Condat 2017)
# ============================================================================

def reference_taut_string(items: Sequence[Tuple[Any, Any, Any, Any]]) -> Tuple[List[Any], Any]:
    """Classical O(n) double-deque funnel taut-string solver for weighted 1D Fused Lasso.

    Input: key-sorted (key, w, y, lam) tuples with w > 0, lam >= 0.
    Returns (x_star, objective).
    """
    n = len(items)
    if n == 0:
        return [], 0
    if n == 1:
        return [items[0][2]], 0

    # Build cumulative sum diagram gates: (W_i, lo_i, hi_i) for i = 0..n
    W: List[Any] = [0] * (n + 1)
    lo: List[Any] = [0] * (n + 1)
    hi: List[Any] = [0] * (n + 1)
    cw: Any = 0
    cy: Any = 0
    q_sum: Any = 0
    for i, (_k, w, y, lam) in enumerate(items, start=1):
        cw += w
        wy = w * y
        cy += wy
        q_sum += wy * y
        W[i] = cw
        if i < n:
            lo[i] = cy - lam
            hi[i] = cy + lam
        else:
            lo[i] = cy
            hi[i] = cy

    # Maintain upper convex chain U and lower concave chain L of funnel from apex (ax, ay)
    # Each deque holds (idx, w, z) with U[0] == L[0] == apex
    U: deque[Tuple[int, Any, Any]] = deque([(0, W[0], lo[0])])
    L: deque[Tuple[int, Any, Any]] = deque([(0, W[0], lo[0])])
    knots: List[Tuple[int, Any, Any]] = [(0, W[0], lo[0])]

    def cross(a: Tuple[int, Any, Any], b: Tuple[int, Any, Any], c: Tuple[int, Any, Any]) -> Any:
        return (b[1] - a[1]) * (c[2] - a[2]) - (b[2] - a[2]) * (c[1] - a[1])

    for i in range(1, n + 1):
        pt_hi = (i, W[i], hi[i])
        pt_lo = (i, W[i], lo[i])

        # 1) Update lower concave chain L with pt_lo (must bend clockwise: cross <= 0)
        while len(L) >= 2 and cross(L[-2], L[-1], pt_lo) >= 0:
            L.pop()
        L.append(pt_lo)
        # Check if pt_lo crosses ABOVE upper chain U
        while len(U) >= 2 and cross(U[0], U[1], pt_lo) >= 0:
            U.popleft()
            if U[0][0] > knots[-1][0]:
                knots.append(U[0])
            L = deque([U[0], pt_lo])

        # 2) Update upper convex chain U with pt_hi (must bend counter-clockwise: cross >= 0)
        while len(U) >= 2 and cross(U[-2], U[-1], pt_hi) <= 0:
            U.pop()
        U.append(pt_hi)
        # Check if pt_hi crosses BELOW lower chain L
        while len(L) >= 2 and cross(L[0], L[1], pt_hi) <= 0:
            L.popleft()
            if L[0][0] > knots[-1][0]:
                knots.append(L[0])
            U = deque([L[0], pt_hi])

    if knots[-1][0] < n:
        knots.append((n, W[n], lo[n]))

    x_star: List[Any] = [0] * n
    energy: Any = 0
    for k in range(len(knots) - 1):
        i0, w0, z0 = knots[k]
        i1, w1, z1 = knots[k + 1]
        dw = w1 - w0
        dz = z1 - z0
        slope = dz / dw
        energy += (dz * dz) / dw
        for idx in range(i0, i1):
            x_star[idx] = slope
    return x_star, (q_sum - energy) / 2


def assert_exact_match(
    tree: TautTree[int], state: Dict[int, Tuple[Fraction, Fraction, Fraction]], ctx: str
) -> None:
    items = sorted((k, w, y, lam) for k, (w, y, lam) in state.items())
    vals = tree.fitted_values()
    verify_kkt_exact(items, vals, tree.objective())
    ref_x, ref_obj = reference_taut_string(items)
    assert vals == ref_x, f"{ctx}: fitted values mismatch against reference taut string"
    assert tree.objective() == ref_obj, f"{ctx}: objective mismatch"
    exp_tv = sum(abs(vals[i + 1] - vals[i]) for i in range(len(vals) - 1))
    assert tree.total_variation() == exp_tv, f"{ctx}: TV mismatch"


def test_adversarial_patterns() -> None:
    n = 48
    patterns = {
        "piecewise_step": [(i, Fraction(1), Fraction(0 if i < 16 else (10 if i < 32 else -5)), Fraction(3)) for i in range(n)],
        "zero_penalty": [(i, Fraction(1 + (i % 3)), Fraction((i * 5) % 9 - 4), Fraction(0)) for i in range(n)],
        "huge_penalty": [(i, Fraction(1 + (i % 2)), Fraction(i % 7), Fraction(500)) for i in range(n)],
        "mixed_zero_nonzero": [(i, Fraction(1), Fraction((i % 6) - 3), Fraction(0 if i % 4 == 0 else 4)) for i in range(n)],
        "oscillating": [(i, Fraction(1), Fraction(10 if i % 2 == 0 else -10), Fraction(2)) for i in range(n)],
    }
    for name, items in patterns.items():
        t = TautTree.from_sorted(items)
        state = {k: (w, y, lam) for k, w, y, lam in items}
        assert_exact_match(t, state, name)
        sub = t.subrange_model(8, 36)
        assert_exact_match(sub, {k: v for k, v in state.items() if 8 <= k <= 36}, f"{name}_subrange")


def test_randomized_exact_fuzz(steps: int = 800, seed: int = 2026) -> None:
    rng = random.Random(seed)
    state: Dict[int, Tuple[Fraction, Fraction, Fraction]] = {}
    tree: TautTree[int] = TautTree.empty()
    snapshots = []

    for step in range(steps):
        op = rng.choices(
            ["upsert", "delete", "subrange", "split_concat", "rollback"],
            weights=[45, 15, 18, 12, 10],
        )[0]
        if op == "upsert":
            k = rng.randint(0, 45)
            w = Fraction(rng.randint(1, 4), rng.randint(1, 2))
            y = Fraction(rng.randint(-8, 8), rng.randint(1, 2))
            lam = Fraction(rng.randint(0, 10), rng.randint(1, 2))
            tree = tree.upsert(k, w, y, lam)
            state[k] = (w, y, lam)
        elif op == "delete" and state:
            k = rng.choice(list(state.keys()))
            tree = tree.delete(k)
            del state[k]
        elif op == "subrange":
            k1, k2 = sorted([rng.randint(0, 45), rng.randint(0, 45)])
            sub = tree.subrange_model(k1, k2)
            assert_exact_match(sub, {k: v for k, v in state.items() if k1 <= k <= k2}, f"fuzz_{step}_sub")
        elif op == "split_concat":
            k = rng.randint(0, 46)
            l, r = tree.split_by_key(k)
            assert_exact_match(l, {kk: v for kk, v in state.items() if kk < k}, f"fuzz_{step}_splitL")
            assert_exact_match(r, {kk: v for kk, v in state.items() if kk >= k}, f"fuzz_{step}_splitR")
            tree = TautTree.concat(l, r)
        elif op == "rollback" and snapshots:
            old_t, old_s = rng.choice(snapshots)
            assert_exact_match(old_t, old_s, f"fuzz_{step}_rollback")
            tree, state = old_t, dict(old_s)

        assert_exact_match(tree, state, f"fuzz_{step}_{op}")
        if step % 30 == 0:
            snapshots.append((tree, dict(state)))

    for idx, (ht, hs) in enumerate(snapshots):
        assert_exact_match(ht, hs, f"final_snapshot_{idx}")


def test_float_denoising_accuracy() -> None:
    rng = random.Random(314159)
    n = 1500
    items = []
    for i in range(n):
        true_sig = 0.0 if i < 400 else (4.0 if i < 900 else (-2.0 if i < 1200 else 3.0))
        y = true_sig + rng.gauss(0.0, 1.0)
        items.append((i, 1.0, y, 5.0))
    t = TautTree.from_sorted(items)
    ref_x, ref_obj = reference_taut_string(items)
    got_x = t.fitted_values()
    max_err = max(abs(a - b) for a, b in zip(got_x, ref_x))
    assert max_err < 1e-10, f"max_err={max_err}"
    assert math.isclose(t.objective(), ref_obj, rel_tol=1e-9, abs_tol=1e-9)


def run_benchmarks() -> None:
    print("\n=== Empirical Scaling Benchmark (TautTree vs. O(n) Taut-String Funnel) ===")
    print(f"{'n':>7} | {'Build(ms)':>10} | {'Upsert(us)':>11} | {'RefO(n)(us)':>11} | {'Speedup':>8} | {'Subrange(us)':>12} | {'Query(us)':>10} | {'Segs m':>7}")
    print("-" * 98)
    rng = random.Random(2026)
    for n in [256, 1024, 4096, 16384, 32768]:
        # Piecewise-constant signal + Gaussian noise (standard TV denoising benchmark)
        items = []
        for i in range(n):
            block = (i * 12) // n
            true_val = ((block * 7) % 5) * 2.5 - 5.0
            items.append((i, 1.0, true_val + rng.gauss(0.0, 1.0), 4.0))

        t0 = time.perf_counter()
        tree = TautTree.from_sorted(items)
        build_ms = (time.perf_counter() - t0) * 1e3

        num_ops = 80 if n <= 16384 else 40
        upd_keys = [rng.randrange(n) for _ in range(num_ops)]
        upd_ys = [rng.gauss(0.0, 3.0) for _ in range(num_ops)]
        cur = tree
        t0 = time.perf_counter()
        for k, y in zip(upd_keys, upd_ys):
            cur = cur.upsert(k, 1.0, y, 4.0)
        upsert_us = (time.perf_counter() - t0) * 1e6 / num_ops

        ref_runs = 25 if n <= 4096 else (8 if n == 16384 else 4)
        t0 = time.perf_counter()
        for r in range(ref_runs):
            items[upd_keys[r]] = (upd_keys[r], 1.0, upd_ys[r], 4.0)
            reference_taut_string(items)
        ref_us = (time.perf_counter() - t0) * 1e6 / ref_runs

        sub_ops = 50
        t0 = time.perf_counter()
        for _ in range(sub_ops):
            lo = rng.randrange(0, n // 2)
            hi = lo + n // 2
            sub = tree.subrange_model(lo, hi)
            _ = sub.objective()
        sub_us = (time.perf_counter() - t0) * 1e6 / sub_ops

        q_ops = 1000
        t0 = time.perf_counter()
        for j in range(q_ops):
            _ = tree.fitted_at_rank(j % n)
        query_us = (time.perf_counter() - t0) * 1e6 / q_ops

        speedup = ref_us / upsert_us
        print(
            f"{n:>7} | {build_ms:>10.2f} | {upsert_us:>11.1f} | {ref_us:>11.1f} | "
            f"{speedup:>7.2f}x | {sub_us:>12.1f} | {query_us:>10.2f} | {tree.segment_count():>7}"
        )


if __name__ == "__main__":
    test_adversarial_patterns()
    print("[PASS] Adversarial pattern tests (piecewise step, zero/huge/mixed lambda, oscillating)")
    test_randomized_exact_fuzz(steps=800, seed=2026)
    print("[PASS] 800-step exact rational (Fraction) KKT + reference-solver + persistence fuzz test")
    test_float_denoising_accuracy()
    print("[PASS] Floating-point TV denoising accuracy test (n=1500, max_err < 1e-10)")
    run_benchmarks()
