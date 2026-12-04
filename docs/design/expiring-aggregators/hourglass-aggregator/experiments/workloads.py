"""Workload generators and the measurement harness for the experiments.

Every experiment counts invocations of the monoid operation.  The monoid is
integer addition, so each run also checks the reported total against the
exact live count.
"""

import math
import os
import random
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "src"))

from baselines import SlotTree, TwoStacks  # noqa: E402
from hourglass import Hourglass  # noqa: E402


class CountingAdd:
    __slots__ = ("count",)

    def __init__(self):
        self.count = 0

    def __call__(self, a, b):
        self.count += 1
        return a + b


def make(structure, op):
    if structure == "hourglass":
        return Hourglass(op)
    if structure == "radix":
        return Hourglass(op, chains=False)
    if structure == "slot_tree":
        return SlotTree(op)
    if structure == "two_stacks":
        return TwoStacks(op)
    raise KeyError(structure)


def lifetime_sampler(kind, w, rng):
    """Lifetime distributions, parameterized so that with one arrival per
    tick the live population is of order w."""
    if kind == "fifo":
        return lambda: w
    if kind == "jitter":                      # bounded disorder: late by up to w/4
        q = max(1, w // 4)
        return lambda: w - rng.randrange(0, q)
    if kind == "uniform":
        return lambda: rng.randrange(1, 2 * w + 1)
    if kind == "loguniform":                  # every scale from 1 to 4w equally likely
        top = math.log2(4 * w)
        return lambda: max(1, int(2.0 ** (rng.random() * top)))
    raise KeyError(kind)


def steady_state(structure, kind, w, seed=1, warm=4, measure=2, gap=1):
    """One arrival every `gap` ticks, lifetimes scaled by `gap`; a query after
    every insert and after every clock advance.  Warm up for warm*w arrivals
    (at least the longest lifetime), then measure over measure*w arrivals.

    Returns monoid operations per item in the measured window, the mean live
    population, the peak number of occupied levels and seconds per item.
    """
    rng = random.Random(seed)
    op = CountingAdd()
    s = make(structure, op)
    draw = lifetime_sampler(kind, w, rng)
    now = rng.randrange(1 << 40)              # an arbitrary, unaligned origin
    s.now = now
    n_warm, n_meas = warm * w, measure * w
    live_sum = 0
    ops0 = t0 = None
    for i in range(n_warm + n_meas):
        if i == n_warm:
            ops0 = op.count
            t0 = time.perf_counter()
            if structure in ("hourglass", "radix"):
                s.max_levels = s.occupied_levels()
        s.insert(1, now + gap * draw())
        s.query()
        now += gap
        s.advance(now)
        total = s.query()
        n = len(s)
        assert (total or 0) == n              # exactness check on every step
        if i >= n_warm:
            live_sum += n
    elapsed = time.perf_counter() - t0
    return {
        "structure": structure,
        "workload": kind,
        "w": w,
        "gap": gap,
        "items": n_meas,
        "ops_per_item": (op.count - ops0) / n_meas,
        "mean_live": live_sum / n_meas,
        "max_levels": getattr(s, "max_levels", None),
        "sec_per_item": elapsed / n_meas,
    }


def ratio_sweep(structure, log_rho, live=4096, base=1 << 13, seed=1):
    """Lifetimes log-uniform on [base, base * 2**log_rho] ticks on a sparse
    clock; the arrival gap is chosen so that about `live` items are alive.
    Measures operations per item against the lifetime ratio rho."""
    rng = random.Random(seed)
    op = CountingAdd()
    s = make(structure, op)
    if log_rho == 0:
        mean = float(base)
        draw = lambda: base
    else:
        rho = 2.0 ** log_rho
        mean = base * (rho - 1) / math.log(rho)
        draw = lambda: int(base * 2.0 ** (rng.random() * log_rho))
    gap = max(1, int(mean / live))
    longest = base << log_rho
    n_warm = longest // gap + live
    n_meas = 8 * live
    now = rng.randrange(1 << 40)
    s.now = now
    live_sum = 0
    levels_sum = 0
    ops0 = None
    for i in range(n_warm + n_meas):
        if i == n_warm:
            ops0 = op.count
        s.insert(1, now + draw())
        s.query()
        now += gap
        s.advance(now)
        total = s.query()
        n = len(s)
        assert (total or 0) == n
        if i >= n_warm:
            live_sum += n
            if structure == "hourglass":
                levels_sum += s.occupied_levels()
    return {
        "structure": structure,
        "log2_rho": log_rho,
        "gap": gap,
        "items": n_meas,
        "ops_per_item": (op.count - ops0) / n_meas,
        "mean_live": live_sum / n_meas,
        "mean_levels": levels_sum / n_meas if structure == "hourglass" else None,
    }


def bulk_jump(structure, kind, w, delta, seed=1):
    """Reach the steady state of `steady_state` (one arrival per tick, 4*w
    arrivals), then advance the clock by `delta` ticks in a single call and
    report the monoid operations spent by that call plus the next query."""
    rng = random.Random(seed)
    op = CountingAdd()
    s = make(structure, op)
    draw = lifetime_sampler(kind, w, rng)
    now = rng.randrange(1 << 40)
    s.now = now
    for _ in range(4 * w):
        s.insert(1, now + draw())
        now += 1
        s.advance(now)
    assert s.query() == len(s)
    before_n, before_ops = len(s), op.count
    levels = s.occupied_levels() if structure == "hourglass" else None
    s.advance(now + delta)
    total = s.query()
    assert (total or 0) == len(s)
    return {
        "structure": structure,
        "workload": kind,
        "w": w,
        "delta": delta,
        "live_before": before_n,
        "levels_before": levels,
        "expired": before_n - len(s),
        "ops": op.count - before_ops,
    }


