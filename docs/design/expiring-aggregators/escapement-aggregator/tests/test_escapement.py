"""Randomized differential tests and operation-count checks for the Escapement.

Run:  python3 tests/test_escapement.py            (from the package root)
"""

import math
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "src"))

from baselines import BruteForce  # noqa: E402
from escapement import (Escapement, block_size, depth, row_bound,  # noqa: E402
                        tick_bound, value_bound)


class Counter:
    """Wraps a binary operation and counts its invocations."""

    def __init__(self, fn):
        self.fn = fn
        self.count = 0

    def __call__(self, a, b):
        self.count += 1
        return self.fn(a, b)


MONOIDS = {
    "sum": lambda a, b: a + b,                      # commutative, not idempotent
    "max": max,                                     # semilattice
    "or": lambda a, b: a | b,                       # semilattice on bit sets
    "minmax": lambda a, b: (min(a[0], b[0]), max(a[1], b[1])),
    "poly": lambda a, b: (a[0] + b[0], a[1] + b[1], a[2] * b[2] % 1000003),
}


def make_value(name, rng):
    if name == "sum":
        return rng.randrange(1, 10**6)
    if name == "max":
        return rng.randrange(10**9)
    if name == "or":
        return 1 << rng.randrange(200)
    if name == "minmax":
        v = rng.randrange(10**9)
        return (v, v)
    if name == "poly":
        return (1, rng.randrange(10**6), rng.randrange(2, 1000003))
    raise KeyError(name)


def lifetime(kind, rng, w):
    if kind == "fifo":
        return w
    if kind == "uniform":
        return rng.randrange(1, w + 1)
    if kind == "loguniform":
        return max(1, min(w, int(2 ** rng.uniform(0, math.log2(w + 1)))))
    if kind == "tiny":
        return rng.randrange(1, 4)
    if kind == "long":                     # beyond the horizon: uses the far Hourglass
        return rng.randrange(1, 6 * w + 2)
    if kind == "edge":                     # lifetimes that end on block and epoch boundaries
        return rng.choice([1, 2, w - 1, w, w + 1, 2 * w, 2 * w + 1, 3 * w]) if w > 1 \
            else rng.choice([1, 2, 3])
    raise KeyError(kind)


def run_differential(seed, monoid, kind, w, order, steps, start=0, jump=1):
    rng = random.Random(seed)
    fn = MONOIDS[monoid]
    esc = Escapement(fn, horizon=w, order=order, start=start)
    ref = BruteForce(fn)
    ref.now = start
    now = start
    for _ in range(steps):
        r = rng.random()
        if r < 0.55:
            v = make_value(monoid, rng)
            e = now + max(1, lifetime(kind, rng, w))
            esc.insert(v, e)
            ref.insert(v, e)
        elif r < 0.9:
            now += rng.randrange(1, jump + 1)
            esc.advance(now)
            ref.advance(now)
        a, b = esc.query(), ref.query()
        if a != b:
            raise AssertionError(
                f"mismatch seed={seed} monoid={monoid} kind={kind} w={w} order={order} "
                f"now={now}: {a!r} != {b!r}")
    for _ in range(4):                     # drain
        now += rng.randrange(1, 3 * w + 2)
        esc.advance(now)
        ref.advance(now)
        assert esc.query() == ref.query()


def test_differential():
    runs = 0
    for w in (1, 2, 3, 4, 5, 7, 8, 9, 16, 31, 64, 65, 66, 100, 130, 257, 1000, 5000):
        for order in (1, 2, 3, 4):
            for kind in ("uniform", "loguniform", "tiny", "long", "edge", "fifo"):
                monoid = ("sum", "max", "or", "minmax", "poly")[runs % 5]
                for jump in (1, 3, max(1, w // 2), 4 * w):
                    run_differential(1000 + runs, monoid, kind, w, order, 500,
                                     start=(0 if runs % 3 else 12345 + runs), jump=jump)
                    runs += 1
    for w, order in ((5000, 2), (5000, 3), (5000, 4), (70000, 3), (300, 2)):
        for kind in ("uniform", "loguniform", "long"):
            run_differential(runs, "poly", kind, w, order, 12000, start=7 * w + 3, jump=9)
            runs += 1
    return f"{runs} differential runs"


def test_tick_equals_jump():
    """advance(t) in one step and tick by tick give the same sums, and no more operations."""
    for seed in range(40):
        rng = random.Random(seed)
        w = rng.choice([8, 65, 100, 513])
        order = rng.choice([1, 2, 3])
        c1, c2 = Counter(MONOIDS["poly"]), Counter(MONOIDS["poly"])
        a = Escapement(c1, horizon=w, order=order)
        b = Escapement(c2, horizon=w, order=order)
        now = 0
        for _ in range(300):
            for _ in range(rng.randrange(0, 4)):
                v = make_value("poly", rng)
                e = now + rng.randrange(1, 2 * w)
                a.insert(v, e)
                b.insert(v, e)
            step = rng.randrange(1, w)
            for t in range(now + 1, now + step + 1):
                a.advance(t)
            now += step
            b.advance(now)
            assert a.query() == b.query()
        assert c2.count <= c1.count, (c1.count, c2.count)
    return "40 runs"


def test_operation_bounds():
    """Theorem 2: at most (2k+1) N + (tau_k(W) + 2) T operations, lifetimes <= W."""
    worst = 0.0
    cases = 0
    for w in (64, 100, 256, 1000, 4096):
        for order in (1, 2, 3):
            for kind in ("uniform", "loguniform", "fifo", "tiny"):
                for density in (0.3, 1, 4, 16):
                    rng = random.Random(hash((w, order, kind, density)) & 0xFFFF)
                    op = Counter(MONOIDS["sum"])
                    esc = Escapement(op, horizon=w, order=order)
                    n = 0
                    ticks = 5 * w
                    slack = 0
                    for t in range(1, ticks + 1):
                        k = int(density) + (rng.random() < density - int(density))
                        for _ in range(k):
                            esc.insert(rng.randrange(1, 100), esc.now + lifetime(kind, rng, w))
                            n += 1
                        esc.query()
                        esc.advance(t)
                        esc.query()
                        bound = value_bound(order) * n + (tick_bound(order, w) + 2) * t + slack
                        assert op.count <= bound, (w, order, kind, density, t, op.count, bound)
                    worst = max(worst, op.count / (value_bound(order) * n
                                                   + (tick_bound(order, w) + 2) * ticks))
                    cases += 1
    return f"{cases} cases, largest measured/bound ratio {worst:.3f}"


def test_per_value_bound():
    """With no tick between them, N insertions cost at most (2k+1) N operations."""
    for w in (65, 300, 5000):
        for order in (1, 2, 3, 4):
            rng = random.Random(w * 10 + order)
            op = Counter(MONOIDS["sum"])
            esc = Escapement(op, horizon=w, order=order, start=rng.randrange(10 * w))
            esc.query()
            n = 3000
            for _ in range(n):
                esc.insert(1, esc.now + rng.randrange(1, w + 1))
                esc.query()
            assert op.count <= (2 * order + 1) * n, (w, order, op.count)
            # the chains are built later, when the blocks start; count them as well
            base = esc.now
            for t in range(base + 1, base + 2 * w + 2):
                esc.advance(t)
            assert esc.query() is None
    return "ok"


def test_row_functions():
    """Block sizes are proper and row_bound dominates tick_bound and is monotone."""
    for order in (1, 2, 3, 4, 5):
        prev = 0
        for n in list(range(1, 3000)) + [2**e + d for e in range(12, 70, 3) for d in (-1, 0, 1)]:
            g = row_bound(order, n)
            assert g >= prev or n > 3000, (order, n)
            if n < 3000:
                prev = g
            assert tick_bound(order, n) <= g + 1e-9, (order, n, tick_bound(order, n), g)
            if n >= 2:
                b = block_size(order, n)
                assert 1 <= b < n
                if order > 1 and n > 64:
                    assert 2 * b < n
                    r = -(-n // b)
                    assert tick_bound(order - 1, r) <= b
    assert tick_bound(1, 1 << 16) == 32
    assert tick_bound(1, 1000) == 20
    return (f"tau_2(2^16)={tick_bound(2, 1 << 16):.2f} tau_3(2^16)={tick_bound(3, 1 << 16):.2f} "
            f"tau_2(2^64)={tick_bound(2, 1 << 64):.2f}")


def test_edge_cases():
    op = Counter(MONOIDS["sum"])
    esc = Escapement(op, horizon=10, order=2)
    assert esc.query() is None
    esc.insert(5, 1)
    assert esc.query() == 5 and op.count == 0
    esc.insert(7, 1)
    assert esc.query() == 12
    esc.tick()
    assert esc.query() is None
    for bad in (1, 0, -3):
        try:
            esc.insert(1, bad)
        except ValueError:
            pass
        else:
            raise AssertionError("insert in the past accepted")
    try:
        esc.advance(0)
    except ValueError:
        pass
    else:
        raise AssertionError("clock went back")
    esc.insert(1, 10**12)                  # very long lifetime
    esc.advance(10**12 - 1)
    assert esc.query() == 1
    esc.advance(10**12)
    assert esc.query() is None
    esc.advance(10**15)
    assert esc.query() is None
    return "ok"


def test_fifo_is_cheap():
    """Equal lifetimes: one operation per value while the block lasts, one in the chain."""
    w = 1024
    op = Counter(MONOIDS["sum"])
    esc = Escapement(op, horizon=w, order=2)
    n = 0
    for t in range(1, 6 * w):
        for _ in range(8):
            esc.insert(1, esc.now + w)
            n += 1
        esc.advance(t)
        assert esc.query() == 8 * min(t, w - 1)
    assert esc.query() == 8 * (w - 1)
    per_value = (op.count - (tick_bound(2, w) + 2) * 6 * w) / n
    assert per_value <= 3
    return f"{op.count / n:.2f} operations per value at 8 values per tick"


TESTS = [test_differential, test_tick_equals_jump, test_operation_bounds,
         test_per_value_bound, test_row_functions, test_edge_cases, test_fifo_is_cheap]

if __name__ == "__main__":
    import time
    for test in TESTS:
        t0 = time.time()
        msg = test()
        print(f"{test.__name__:28s} passed  {msg}  [{time.time() - t0:.1f}s]")
    print("all tests passed")
