"""Measurements reported in the paper.

Counts, not seconds, carry the claims: nodes allocated per update (which is
also the space a new version costs) and nodes inspected per query.  Wall-clock
medians are recorded as a secondary check; both structures are pure Python.

    E1  cost of insert_gap as the number of straddling intervals grows
    E2  cost of every update as n grows
    E3  nodes inspected by a stabbing query as the answer size grows
    E4  label writes in the order-maintenance arena

Usage:  python bench/experiments.py OUTDIR
"""

import csv
import math
import os
import random
import statistics
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

from elastic import pst                                   # noqa: E402
from elastic import baseline as bl                        # noqa: E402
from elastic.eim import ElasticIntervalMap                # noqa: E402
from elastic.baseline import LazyOffsetIntervalTree       # noqa: E402
from elastic.om import OrderList                          # noqa: E402


def write(outdir, name, header, rows):
    path = os.path.join(outdir, name)
    with open(path, "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(header)
        w.writerows(rows)
    return path


# ---------------------------------------------------------------------- E1
def e1_straddlers(n=1 << 14, edits=200, seed=1):
    W = 10 ** 6
    P = W // 2
    rows = []
    for s in (0, 1, 4, 16, 64, 256, 1024, 4096, 16384):
        rng = random.Random(seed)
        ivs = [(j, W - j) for j in range(s)]                 # all contain P
        for _ in range(n - s):
            side = rng.random() < 0.5
            lo = rng.randrange(20000, P - 2000) if side else rng.randrange(P + 2000, W - 20000)
            ivs.append((lo, lo + 5))
        rng.shuffle(ivs)
        m = ElasticIntervalMap.empty()
        b = LazyOffsetIntervalTree(seed)
        for k, (lo, hi) in enumerate(ivs):
            m, _ = m.insert(lo, hi)
            b.insert(k, lo, hi)
        points = [P + rng.randrange(-500, 501) for _ in range(edits)]
        ea, et, bv, bt = [], [], [], []
        for p in points:
            a0 = pst.ALLOC[0]
            t0 = time.perf_counter()
            m = m.insert_gap(p, 1)
            et.append(time.perf_counter() - t0)
            ea.append(pst.ALLOC[0] - a0)
            v0 = bl.VISIT[0]
            t0 = time.perf_counter()
            b.insert_gap(p, 1)
            bt.append(time.perf_counter() - t0)
            bv.append(bl.VISIT[0] - v0)
        q = P + 1000                                        # sanity: both agree
        got = sorted((lo, hi) for _, lo, hi in m.stab(q))
        assert got == sorted((lo, hi) for _, lo, hi in b.stab(q))
        assert len(got) == s
        rows.append((n, s, statistics.mean(ea), max(ea), statistics.mean(bv), max(bv),
                     statistics.median(et) * 1e6, statistics.median(bt) * 1e6))
        print("E1", rows[-1], flush=True)
    return ("n", "straddlers", "eim_alloc_mean", "eim_alloc_max", "base_visit_mean",
            "base_visit_max", "eim_us_median", "base_us_median"), rows


# ---------------------------------------------------------------------- E2
def e2_scaling(exps=range(8, 17), ops=300, seed=2):
    rows = []
    for e in exps:
        n = 1 << e
        rng = random.Random(seed + e)
        W = 10 * n
        m = ElasticIntervalMap.empty()
        hs = []
        w0 = m._arena.lows.label_writes + m._arena.highs.label_writes
        for _ in range(n):
            lo = rng.randrange(W)
            m, iv = m.insert(lo, lo + int(math.exp(rng.uniform(0, math.log(W)))))
            hs.append(iv)
        writes = (m._arena.lows.label_writes + m._arena.highs.label_writes - w0) / (2 * n)
        height = max(pst.height(m._L), pst.height(m._H))

        def measure(fn):
            al, tm = [], []
            for _ in range(ops):
                a0 = pst.ALLOC[0]
                t0 = time.perf_counter()
                fn()
                tm.append(time.perf_counter() - t0)
                al.append(pst.ALLOC[0] - a0)
            return statistics.mean(al), max(al), statistics.median(tm) * 1e6

        def do_ins():
            lo = rng.randrange(W)
            m.insert(lo, lo + int(math.exp(rng.uniform(0, math.log(W)))))

        res = {
            "insert": measure(do_ins),
            "remove": measure(lambda: m.remove(rng.choice(hs))),
            "insert_gap": measure(lambda: m.insert_gap(rng.randrange(W), 1 + rng.randrange(9))),
            "delete_gap": measure(lambda: m.delete_gap(rng.randrange(W), 1 + rng.randrange(W // 50))),
        }
        for op, (mean, mx, us) in res.items():
            rows.append((n, op, mean, mx, us, height, writes))
        print("E2", n, height, {k: round(v[0], 1) for k, v in res.items()}, flush=True)
    return ("n", "op", "alloc_mean", "alloc_max", "us_median", "height",
            "label_writes_per_handle"), rows


# ---------------------------------------------------------------------- E3
def e3_stab(n=1 << 15, seed=3, reps=5):
    rng = random.Random(seed)
    W = 10 * n
    order = list(range(n))
    rng.shuffle(order)
    base = ElasticIntervalMap.empty()
    handle = {}
    for i in order:
        base, iv = base.insert(10 * i, 10 * i + 3)
        handle[i] = iv
    rows = []
    for k in (0, 1, 4, 16, 64, 256, 1024, 4096, 16384):
        ev, el, bv = [], [], []
        for r in range(reps):
            rr = random.Random(seed * 1000 + k + r)
            chosen = rr.sample(range(n), k)             # scattered in low order
            m = base
            for i in chosen:
                m = m.remove(handle[i])
                m, _ = m.insert(10 * i, W + 100 + i)
            b = LazyOffsetIntervalTree(seed + r)
            cs = set(chosen)
            for i in order:
                b.insert(i, 10 * i, (W + 100 + i) if i in cs else 10 * i + 3)
            v0 = pst.VISIT[0]
            got = m.stab(W)
            ev.append(pst.VISIT[0] - v0)
            v0 = pst.VISIT[0]
            lows = m.stab_lows(W)
            el.append(pst.VISIT[0] - v0)
            v0 = bl.VISIT[0]
            ref = b.stab(W)
            bv.append(bl.VISIT[0] - v0)
            assert len(got) == len(lows) == len(ref) == k
            assert sorted((lo, hi) for _, lo, hi in got) == sorted((lo, hi) for _, lo, hi in ref)
        rows.append((n, k, statistics.mean(ev), statistics.mean(el), statistics.mean(bv)))
        print("E3", rows[-1], flush=True)
    return ("n", "k", "eim_visit_both_trees", "eim_visit_one_tree", "base_visit"), rows


# ---------------------------------------------------------------------- E4
def e4_arena(n=1 << 16, seed=4):
    rows = []
    rng = random.Random(seed)
    for pattern in ("append", "same_spot", "random"):
        ol = OrderList()
        nodes = [ol.head]
        worst = 0
        for _ in range(n):
            w0 = ol.label_writes
            if pattern == "append":
                x = nodes[-1]
            elif pattern == "same_spot":
                x = ol.head
            else:
                x = rng.choice(nodes)
            nodes.append(ol.insert_after(x))
            worst = max(worst, ol.label_writes - w0)
        labels = []
        h = ol.head
        while h is not None:
            labels.append(h.label)
            h = h.next
        assert all(a < b for a, b in zip(labels, labels[1:])) and len(labels) == n + 1
        rows.append((pattern, n, ol.label_writes / n, worst, ol.rebalances))
        print("E4", rows[-1], flush=True)
    return ("pattern", "n", "label_writes_per_insert", "worst_single_insert", "rebalances"), rows


if __name__ == "__main__":
    out = sys.argv[1] if len(sys.argv) > 1 else "."
    os.makedirs(out, exist_ok=True)
    for name, fn in (("e1_straddlers.csv", e1_straddlers), ("e2_scaling.csv", e2_scaling),
                     ("e3_stab.csv", e3_stab), ("e4_arena.csv", e4_arena)):
        header, rows = fn()
        print("wrote", write(out, name, header, rows))
