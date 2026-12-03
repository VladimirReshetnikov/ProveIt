"""Differential tests against the brute-force model.

Covers: every operation and tie mode; structural invariants after every
update; persistence (old versions re-verified long after they were created);
branching (several futures grown from one retained version).
"""

import random
import sys
import os

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from elastic.eim import ElasticIntervalMap          # noqa: E402
from elastic.model import Model                     # noqa: E402
from elastic.baseline import LazyOffsetIntervalTree  # noqa: E402
from elastic import pst                             # noqa: E402


def same(m, model, handles, rng, span, probes=6):
    assert len(m) == len(model.d)
    got = sorted((iv.id, lo, hi) for iv, lo, hi in m.items())
    want = sorted((k, lo, hi) for k, (lo, hi) in model.d.items())
    assert got == want, (got[:5], want[:5])
    for _ in range(probes):
        q = rng.randrange(span)
        want = model.stab(q)
        got = sorted((iv.id, lo, hi) for iv, lo, hi in m.stab(q))
        assert got == want, (q, got, want)
        assert m.count_stab(q) == len(want)
        assert sorted((iv.id, lo) for iv, lo in m.stab_lows(q)) == \
            [(k, lo) for k, lo, _ in want]
        a = rng.randrange(span)
        b = a + rng.randrange(span // 4 + 1)
        assert sorted((iv.id, lo, hi) for iv, lo, hi in m.overlap(a, b)) == \
            model.overlap(a, b)
    if handles:
        for k in rng.sample(sorted(handles), min(3, len(handles))):
            assert m.endpoints(handles[k]) == tuple(model.d[k])


def step(m, model, handles, rng, span, weights):
    op = rng.choices(("ins", "rem", "gap", "cut"), weights)[0]
    if op == "ins" or not handles:
        kind = rng.random()
        lo = rng.randrange(span)
        if kind < 0.15:
            hi = lo                                  # empty interval
        elif kind < 0.5:
            hi = lo + rng.randrange(4)               # short
        else:
            hi = lo + rng.randrange(span)            # long
        m, iv = m.insert(lo, hi, value=("v", lo))
        handles[iv.id] = iv
        model.insert(iv.id, lo, hi)
    elif op == "rem":
        k = rng.choice(sorted(handles))
        m = m.remove(handles.pop(k))
        model.remove(k)
    elif op == "gap":
        p = rng.randrange(span)
        d = rng.randrange(1, 6)
        mode = rng.choice(("before", "after", "inside"))
        m = m.insert_gap(p, d, mode)
        model.insert_gap(p, d, mode)
    else:
        p = rng.randrange(span)
        d = rng.randrange(1, max(2, span // 3))
        m = m.delete_gap(p, d)
        model.delete_gap(p, d)
    return m


def run(seed, steps, span, weights, check_every=1):
    rng = random.Random(seed)
    m = ElasticIntervalMap.empty()
    model = Model()
    handles = {}
    snapshots = []
    for i in range(steps):
        m = step(m, model, handles, rng, span, weights)
        if i % check_every == 0:
            m.check()
            same(m, model, handles, rng, span * 2)
        if i % 37 == 0:
            snapshots.append((m, model.copy(), dict(handles)))
    # persistence: every retained version still answers as it did
    for old, omodel, ohandles in snapshots:
        old.check()
        same(old, omodel, ohandles, rng, span * 2, probes=3)
    # branching: grow three independent futures from retained versions
    for old, omodel, ohandles in snapshots[:: max(1, len(snapshots) // 4)]:
        for _ in range(3):
            b, bm, bh = old, omodel.copy(), dict(ohandles)
            for _ in range(25):
                b = step(b, bm, bh, rng, span, weights)
            b.check()
            same(b, bm, bh, rng, span * 2, probes=3)
        old.check()
        same(old, omodel, ohandles, rng, span * 2, probes=2)
    return len(m)


def test_mixed_small_span():        # many ties, many collapses
    for seed in range(12):
        run(seed, 400, 12, (4, 2, 3, 2))


def test_mixed_wide_span():
    for seed in range(8):
        run(100 + seed, 500, 400, (5, 2, 3, 1))


def test_grow_then_shrink():
    for seed in range(4):
        run(200 + seed, 500, 60, (8, 1, 2, 1))
        run(300 + seed, 500, 60, (2, 6, 2, 1))


def test_removed_handle_raises():
    m = ElasticIntervalMap.empty()
    m1, a = m.insert(1, 5)
    m2, b = m1.insert(2, 3)
    m3 = m2.remove(a)
    assert a in m2 and a not in m3 and b in m3 and a not in m
    for bad in (m, m3):
        try:
            bad.remove(a)
        except KeyError:
            pass
        else:
            raise AssertionError("expected KeyError")
    assert m2.endpoints(a) == (1, 5)        # still valid in the old version


def test_height_bound():
    import math
    rng = random.Random(7)
    m = ElasticIntervalMap.empty()
    hs = []
    for i in range(4000):                   # sorted insertion: worst for naive trees
        m, iv = m.insert(i, i + rng.randrange(50))
        hs.append(iv)
    assert pst.height(m._L) <= 2 * math.log2(len(m)) + 2
    assert pst.height(m._H) <= 2 * math.log2(len(m)) + 2
    rng.shuffle(hs)
    for iv in hs[:3500]:
        m = m.remove(iv)
    m.check()
    assert pst.height(m._L) <= 2 * math.log2(len(m)) + 2


def test_baseline_agrees():
    rng = random.Random(11)
    base = LazyOffsetIntervalTree()
    model = Model()
    for k in range(600):
        lo = rng.randrange(300)
        hi = lo + rng.randrange(300)
        base.insert(k, lo, hi)
        model.insert(k, lo, hi)
        if k % 3 == 0:
            p, d = rng.randrange(600), rng.randrange(1, 5)
            base.insert_gap(p, d)
            model.insert_gap(p, d, "before")
        q = rng.randrange(700)
        assert sorted(base.stab(q)) == model.stab(q)


if __name__ == "__main__":
    for name, fn in sorted(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
