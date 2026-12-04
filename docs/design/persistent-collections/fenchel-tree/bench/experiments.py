"""The measurements reported in the paper.

    python bench/experiments.py bench/results

Counts (nodes allocated, nodes visited) are exact and machine-independent;
the two timing columns of E3 are wall-clock seconds on whatever runs this.
"""
import csv
import math
import os
import random
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

from fenchel import tree as T                                   # noqa: E402
from fenchel.apps import fused_lasso, isotonic                  # noqa: E402
from fenchel.plq import PLQ                                     # noqa: E402


def staircase(n):
    """2n edges: n kinks alternating with n pieces, every other piece quadratic."""
    edges = []
    for i in range(n):
        edges.append((0, 1 + i % 3))
        edges.append((2, i % 2))
    return PLQ.from_edges(0, 0, 0, 0, 0, edges)


def cost(fn):
    a, v = T.ALLOC[0], T.VISIT[0]
    fn()
    return T.ALLOC[0] - a, T.VISIT[0] - v


def write(path, header, rows):
    with open(path, "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(header)
        w.writerows(rows)


def e1_local(out):
    """Cost of one operation against the number of edges."""
    rows = []
    for k in range(6, 18):
        n = 2 ** k
        base = staircase(n)
        # the same function seen through a chain of pending maps
        tagged = base.conj().moreau(2).add_quadratic(1, 3).conj().scale(F(1, 2)).reflect()
        for state, f in (("plain", base), ("tagged", tagged)):
            lo, hi = f.x0, f._end()[0]
            rng = random.Random(k)
            ops = {
                "eval (visits)": lambda x: cost(lambda: f.eval(x))[1],
                "subdiff (visits)": lambda x: cost(lambda: f.subdiff(x))[1],
                "add_kink": lambda x: cost(lambda: f.add_kink(x, 1))[0],
                "restrict": lambda x: cost(lambda: f.restrict(x, x + (hi - lo) / 8))[0],
                "clamp_slopes": lambda x: cost(lambda: f.clamp_slopes(
                    f.subdiff(x)[0], f.subdiff(x)[0] + 50))[0],
                "conj": lambda x: cost(f.conj)[0],
                "moreau": lambda x: cost(lambda: f.moreau(3))[0],
                "conj + eval (visits)": lambda x: cost(lambda: f.conj().eval(f.subdiff(x)[0]))[1],
            }
            for name, op in ops.items():
                xs = [lo + (hi - lo) * F(rng.randint(1, 10 ** 6 - 1), 10 ** 6) for _ in range(200)]
                cs = [op(x) for x in xs]
                rows.append((len(f), state, name, round(sum(cs) / len(cs), 3), max(cs)))
        print("E1", len(base), flush=True)
    write(os.path.join(out, "e1_local.csv"), ["edges", "state", "operation", "mean", "max"], rows)


def e2_merge(out):
    """Nodes allocated by f + g against the size of the smaller argument."""
    rows = []
    for kN in (13, 17):
        f = staircase(2 ** (kN - 1))
        N = len(f)
        span = f._end()[0]
        for kind in ("kinks", "quadratic pieces"):
            for km in range(0, kN + 1):
                m = 2 ** km
                rng = random.Random(1000 * kN + km)
                cuts = sorted(rng.sample(range(1, 4 * span), m))
                if kind == "kinks":
                    edges, prev = [], 0
                    for c in cuts:
                        edges += [(F(c - prev, 4), 0), (0, 1 + c % 2)]
                        prev = c
                else:
                    edges, prev = [], 0
                    for i, c in enumerate(cuts):
                        edges.append((F(c - prev, 4), (1 + i % 2) * F(c - prev, 4)))
                        prev = c
                g = PLQ.from_edges(0, 0, 0, 0, 0, edges)
                M = len(g)
                t0 = time.perf_counter()
                a = T.ALLOC[0]
                h = f.add(g)
                used = T.ALLOC[0] - a
                dt = time.perf_counter() - t0
                rows.append((N, kind, M, used, len(h), h.t.h, round(dt, 5)))
        print("E2", N, flush=True)
    write(os.path.join(out, "e2_merge.csv"),
          ["edges_large", "kind", "edges_small", "allocated", "edges_result", "height", "seconds"], rows)


def e3_end_to_end(out):
    """Two dynamic programs, forward and backward pass, against input length."""
    rows = []
    for k in range(8, 16):
        n = 2 ** k
        rng = random.Random(k)
        for name in ("isotonic L1, falling data", "isotonic L1, random data", "fused lasso, random walk"):
            if name.startswith("isotonic L1, falling"):
                y = [-(i // 2) + rng.randint(-3, 3) for i in range(n)]
                run = lambda s: isotonic(y, loss="l1", sizes=s)
            elif name.startswith("isotonic"):
                y = [rng.randint(-n, n) for _ in range(n)]
                run = lambda s: isotonic(y, loss="l1", sizes=s)
            else:
                y, z = [], 0
                for _ in range(n):
                    z += rng.randint(-4, 4)
                    y.append(z)
                run = lambda s: fused_lasso(y, 6, sizes=s)
            sizes = []
            a = T.ALLOC[0]
            t0 = time.perf_counter()
            run(sizes)
            dt = time.perf_counter() - t0
            used = T.ALLOC[0] - a
            rows.append((name, n, round(dt, 4), used, max(sizes), round(sum(sizes) / n, 2)))
        print("E3", n, flush=True)
    write(os.path.join(out, "e3_end_to_end.csv"),
          ["program", "n", "seconds", "allocated", "max_edges", "mean_edges"], rows)


def reachable(roots):
    seen = set()
    stack = [r for r in roots if r is not None]
    while stack:
        t = stack.pop()
        if id(t) in seen:
            continue
        seen.add(id(t))
        if t.l is not None:
            stack.append(t.l)
        if t.r is not None:
            stack.append(t.r)
    return len(seen)


def e4_versions(out):
    """Space of a history: distinct nodes reachable from 1000 retained versions."""
    rows = []
    V = 1000
    for k in range(6, 17, 2):
        f = staircase(2 ** k)
        N = len(f)
        rng = random.Random(k)
        versions = [f]

        def inside(g):                          # a point strictly inside the corner range
            lo, hi = g.x0, g._end()[0]
            return lo + (hi - lo) * F(rng.randint(1, 10 ** 6 - 1), 10 ** 6)

        for i in range(V):
            g = versions[-1]
            r = i % 4
            if r == 0:
                g = g.add_abs(inside(g), 1)
            elif r == 1:                        # an edit made on the conjugate side
                c = g.conj()
                g = c.add_kink(inside(c), 1).conj()
            elif r == 2:
                g = g.moreau(F(1, 2 + i % 3))
                g = g.add_kink(inside(g), 2)
            else:
                g = g.add_quadratic(1).reflect()
                g = g.add_abs(inside(g), 1).reflect()
            versions.append(g)
        total = reachable([v.t for v in versions])
        first = reachable([versions[0].t])
        rows.append((N, V, total, round((total - first) / V, 2), sum(len(v) for v in versions)))
        print("E4", N, flush=True)
    write(os.path.join(out, "e4_versions.csv"),
          ["edges", "versions", "distinct_nodes", "new_nodes_per_version", "nodes_if_copied"], rows)


def e5_bits(out):
    """Growth of exact rationals along the mixed history of E4 (2048 edges)."""
    def bits(z):
        z = F(z)
        return max(abs(z.numerator).bit_length(), z.denominator.bit_length())

    rng = random.Random(10)
    g = staircase(2 ** 10)

    def inside(h):
        lo, hi = h.x0, h._end()[0]
        return lo + (hi - lo) * F(rng.randint(1, 10 ** 6 - 1), 10 ** 6)

    rows = []
    for i in range(1000):
        r = i % 4
        if r == 0:
            g = g.add_abs(inside(g), 1)
        elif r == 1:
            c = g.conj()
            g = c.add_kink(inside(c), 1).conj()
        elif r == 2:
            g = g.moreau(F(1, 2 + i % 3))
            g = g.add_kink(inside(g), 2)
        else:
            g = g.add_quadratic(1).reflect()
            g = g.add_abs(inside(g), 1).reflect()
        if i + 1 in (10, 100, 250, 500, 1000):
            top = [g.x0, g.s0, g.v, g.t.D0, g.t.D1, g.t.W] + list(g.t.M or ())
            rows.append((i + 1, max(bits(z) for z in top)))
    write(os.path.join(out, "e5_bits.csv"), ["operations", "max_bits_at_root"], rows)


def main(out):
    os.makedirs(out, exist_ok=True)
    e1_local(out)
    e2_merge(out)
    e3_end_to_end(out)
    e4_versions(out)
    e5_bits(out)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "bench/results")
