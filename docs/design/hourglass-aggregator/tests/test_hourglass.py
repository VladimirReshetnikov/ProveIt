"""Randomized differential tests and operation-count checks.

Run:  python3 tests/test_hourglass.py            (from the package root)
"""

import math
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "src"))

from baselines import BruteForce, SlotTree, TwoStacks  # noqa: E402
from hourglass import Hourglass, LazyTournament  # noqa: E402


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


def lifetime(kind, rng, scale):
    if kind == "fifo":
        return scale
    if kind == "uniform":
        return rng.randrange(1, 2 * scale + 1)
    if kind == "loguniform":
        return max(1, int(2 ** rng.uniform(0, math.log2(2 * scale))))
    if kind == "tiny":
        return rng.randrange(1, 4)
    if kind == "mixed":
        return rng.choice([1, 2, 3, scale, scale + 1, 7 * scale, rng.randrange(1, 50 * scale)])
    raise KeyError(kind)


def run_differential(seed, monoid, kind, steps, scale, gap, start, bits=64, chains=True):
    rng = random.Random(seed)
    op = MONOIDS[monoid]
    hg = Hourglass(op, bits=bits, chains=chains, start=start)
    slot = SlotTree(op, capacity=4)
    ref = BruteForce(op)
    slot.now = ref.now = start
    now = start
    for step in range(steps):
        r = rng.random()
        if r < 0.55:
            x = make_value(monoid, rng)
            e = now + lifetime(kind, rng, scale)
            for s in (hg, slot, ref):
                s.insert(x, e)
        elif r < 0.9:
            jump = rng.choice([0, 1, 1, 1, 2, rng.randrange(0, gap + 1)])
            if rng.random() < 0.02:
                jump = rng.randrange(0, 40 * scale + 2)      # bulk expiry
            now += jump
            for s in (hg, slot, ref):
                s.advance(now)
        want = ref.query()
        got = hg.query()
        assert got == want, (seed, monoid, kind, step, got, want)
        assert slot.query() == want
        assert len(hg) == len(ref) == len(slot), (seed, monoid, kind, step)
    # drain completely
    now += 10**7 * scale
    for s in (hg, slot, ref):
        s.advance(now)
    assert hg.query() is None and len(hg) == 0 and hg.occupied_levels() == 0


def test_differential():
    seed = 0
    for monoid in MONOIDS:
        for kind in ("fifo", "uniform", "loguniform", "tiny", "mixed"):
            for scale, gap in ((1, 1), (5, 3), (64, 10), (1000, 300), (10**6, 10**5)):
                for start in (0, 1, 2**20 - 3, 2**40 + 12345, 2**62 - 17):
                    seed += 1
                    run_differential(seed, monoid, kind, 400, scale, gap, start)
    for seed in range(200):                                    # ablation mode
        run_differential(10**6 + seed, "sum", "mixed", 300, 50, 20, seed * 977, chains=False)
    for seed in range(200):                                    # narrow clock
        run_differential(2 * 10**6 + seed, "sum", "uniform", 300, 20, 5, 0, bits=24)


def test_fifo_matches_two_stacks():
    rng = random.Random(7)
    op = MONOIDS["sum"]
    hg, ts = Hourglass(op), TwoStacks(op)
    now = 0
    for _ in range(20000):
        if rng.random() < 0.6:
            x = rng.randrange(1000)
            hg.insert(x, now + 257)
            ts.insert(x, now + 257)
        else:
            now += rng.randrange(0, 3)
            hg.advance(now)
            ts.advance(now)
        assert hg.query() == ts.query()


def test_edge_cases():
    op = MONOIDS["sum"]
    hg = Hourglass(op)
    assert hg.query() is None
    try:
        hg.insert(1, 0)
        raise AssertionError("expiry == now must be rejected")
    except ValueError:
        pass
    hg.insert(5, 1)                      # lives for a single instant
    assert hg.query() == 5
    hg.advance(1)
    assert hg.query() is None
    for _ in range(10):                  # equal expiries
        hg.insert(3, 100)
    hg.insert(4, 99)
    hg.advance(98)
    assert hg.query() == 34
    hg.advance(99)
    assert hg.query() == 30
    hg.advance(100)
    assert hg.query() is None and len(hg) == 0
    hg.insert(1, 2**63)                  # the top level of a 64-bit clock
    hg.insert(2, 2**64 - 1)
    hg.advance(2**63)
    assert hg.query() == 2
    try:
        hg.advance(5)
        raise AssertionError("clock must be monotone")
    except ValueError:
        pass
    try:
        Hourglass(op, bits=8).insert(1, 256)
        raise AssertionError("expiry beyond the clock width must be rejected")
    except ValueError:
        pass


def path_cost_bound(k):
    """Lemma 3 of the paper: nodes on one root path that cost an operation."""
    return 2 * math.floor(math.log2(k)) + 8 if k >= 1 else 0


def test_operation_bounds():
    """Checks the amortized bound of Theorem 1 on every prefix of a run and
    the occupancy bound of Lemma 2 at every step."""
    for kind, scale in (("fifo", 300), ("uniform", 300), ("loguniform", 4096), ("mixed", 77)):
        for seed in range(6):
            rng = random.Random(1000 * seed + scale)
            op = Counter(MONOIDS["sum"])
            hg = Hourglass(op)
            now = rng.randrange(2**40)
            hg.now = now
            inserted = 0
            live = []                                   # (expiry, lifetime) of live items
            for _ in range(6000):
                if rng.random() < 0.5:
                    life = lifetime(kind, rng, scale)
                    hg.insert(1, now + life)
                    live.append((now + life, life))
                    inserted += 1
                else:
                    now += rng.choice([0, 1, 1, 2, 5])
                    hg.advance(now)
                    live = [it for it in live if it[0] > now]
                hg.query()
                # Theorem 1: at most 2 + 1 + 2 * 6 operations per inserted item
                assert op.count <= 15 * inserted, (kind, seed, op.count, inserted)
                if live:
                    lo = min(l for _, l in live)
                    hi = max(l for _, l in live)
                    bound = math.ceil(math.log2(hi)) - math.floor(math.log2(lo)) + 2
                    assert hg.occupied_levels() <= bound, (kind, seed, hg.occupied_levels(), bound)
                else:
                    assert hg.occupied_levels() == 0


def test_fifo_is_constant():
    """Equal lifetimes occupy at most three levels and cost O(1) per item."""
    for life in (1, 2, 3, 100, 4096, 10**6 + 1):
        op = Counter(MONOIDS["sum"])
        hg = Hourglass(op)
        now = 12345678901
        hg.now = now
        n = 20000
        for i in range(n):
            hg.insert(i, now + life)
            hg.query()
            now += 1
            hg.advance(now)
            hg.query()
            assert hg.occupied_levels() <= 3
        assert op.count <= 7 * n, (life, op.count / n)


def test_bulk_expiry_cost():
    """Expiring many items at once costs operations proportional to the
    number of occupied levels, not to the number of expired items."""
    rng = random.Random(3)
    op = Counter(MONOIDS["sum"])
    hg = Hourglass(op)
    n = 50000
    for _ in range(n):
        hg.insert(1, rng.randrange(1, 2**30))
    assert hg.query() == n
    before = op.count
    hg.advance(2**29)                       # the flip pays one operation per survivor
    after_flip = op.count
    live = len(hg)
    assert hg.query() == live
    assert after_flip - before <= live
    hg.advance(2**29 + 2**28)               # expires about half of the rest: pointer move
    expired = live - len(hg)
    assert expired > 5000
    cost = op.count - after_flip
    assert hg.query() == len(hg)
    assert op.count - after_flip <= 70, (cost, op.count - after_flip)


def test_tournament():
    rng = random.Random(5)
    for leaves in (1, 2, 3, 8, 13, 64):
        t = LazyTournament(lambda a, b: a + b, leaves)
        vals = [None] * leaves
        for _ in range(2000):
            i = rng.randrange(leaves)
            v = None if rng.random() < 0.3 else rng.randrange(100)
            t.set(i, v)
            vals[i] = v
            if rng.random() < 0.5:
                live = [x for x in vals if x is not None]
                assert t.total() == (sum(live) if live else None)


if __name__ == "__main__":
    tests = [(k, v) for k, v in sorted(globals().items()) if k.startswith("test_") and callable(v)]
    for name, fn in tests:
        fn()
        print("ok  ", name)
    print(len(tests), "tests passed")
