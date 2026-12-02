#!/usr/bin/env python3
"""
Sanity checks for Section 2 of the paper (planar disordered Ising ferromagnet).

These are finite-volume illustrations; they prove nothing about the infinite
lattice.  They check the two elementary facts used in the proof of Lemma 2.2
in a setting where everything can be enumerated:

Part 1 (exhaustive).  Box Lambda = {1..n}^2 with a ring of frozen boundary
    spins, Dobrushin boundary condition (+ for y > n/2, - for y <= n/2),
    i.i.d. Exp(1) couplings.  All 2^(n^2) configurations are enumerated
    (n = 4).  We check that
      (a) the minimal energy (total coupling of unsatisfied edges) equals the
          first-passage time between the two boundary defects in the dual
          graph (Dijkstra), and
      (b) the set of unsatisfied edges of the minimiser is exactly the dual
          geodesic.

Part 2 (Monte Carlo).  For larger boxes the Dobrushin domain wall is computed
    as the dual geodesic between the two defects.  We record how often the
    wall meets a fixed window around the centre of the box and how far it
    wanders.  Theorem 2.4 of the paper says that, for the infinite-volume
    model, the wall eventually avoids every fixed window.

Requires numpy and scipy only.
"""
import sys
import itertools
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra


def dual_grid(n, rng):
    """Dual graph of the box {1..n}^2 with frozen boundary ring.

    Dual vertex (i, j), 0 <= i, j <= n, stands for the point (i+1/2, j+1/2).
    Horizontal dual edge (i,j)-(i+1,j) crosses the primal edge
        {(i+1, j), (i+1, j+1)};
    vertical dual edge (i,j)-(i,j+1) crosses {(i, j+1), (i+1, j+1)}.
    Every such primal edge has an endpoint in the interior, so the dual graph
    is the full (n+1) x (n+1) grid.  Returns weights wh[i, j], wv[i, j].
    """
    wh = rng.exponential(1.0, size=(n, n + 1))      # i in 0..n-1, j in 0..n
    wv = rng.exponential(1.0, size=(n + 1, n))      # i in 0..n,   j in 0..n-1
    return wh, wv


def dual_geodesic(n, wh, wv, s, t):
    N = n + 1
    idx = lambda i, j: i * N + j
    rows, cols, vals = [], [], []
    for i in range(n):
        for j in range(N):
            rows.append(idx(i, j)); cols.append(idx(i + 1, j)); vals.append(wh[i, j])
    for i in range(N):
        for j in range(n):
            rows.append(idx(i, j)); cols.append(idx(i, j + 1)); vals.append(wv[i, j])
    g = coo_matrix((vals, (rows, cols)), shape=(N * N, N * N)).tocsr()
    dist, pred = dijkstra(g, directed=False, indices=idx(*s), return_predecessors=True)
    path = [idx(*t)]
    while path[-1] != idx(*s):
        path.append(pred[path[-1]])
    path = [(p // N, p % N) for p in path[::-1]]
    return dist[idx(*t)], path


def exhaustive_check(n, rng):
    """Enumerate all configurations of the n x n box; return (ok_energy, ok_set)."""
    m = n // 2
    wh, wv = dual_grid(n, rng)
    # spins on {0..n+1}^2, boundary frozen
    L = n + 2
    base = np.zeros((L, L), dtype=np.int8)          # base[x, y]
    for x in range(L):
        for y in range(L):
            if x in (0, n + 1) or y in (0, n + 1):
                base[x, y] = 1 if y >= m + 1 else -1
    interior = [(x, y) for x in range(1, n + 1) for y in range(1, n + 1)]
    K = len(interior)
    codes = np.arange(2 ** K, dtype=np.int64)
    spins = np.broadcast_to(base, (2 ** K, L, L)).copy()
    for b, (x, y) in enumerate(interior):
        spins[:, x, y] = 2 * ((codes >> b) & 1) - 1
    energy = np.zeros(2 ** K)
    # vertical primal edges {(i+1, j), (i+1, j+1)}  <-> horizontal dual edges
    for i in range(n):
        for j in range(n + 1):
            energy += wh[i, j] * (spins[:, i + 1, j] != spins[:, i + 1, j + 1])
    # horizontal primal edges {(i, j+1), (i+1, j+1)} <-> vertical dual edges
    for i in range(n + 1):
        for j in range(n):
            energy += wv[i, j] * (spins[:, i, j + 1] != spins[:, i + 1, j + 1])
    k = int(np.argmin(energy))
    emin = float(energy[k])
    sp = spins[k]
    unsat = set()
    for i in range(n):
        for j in range(n + 1):
            if sp[i + 1, j] != sp[i + 1, j + 1]:
                unsat.add(((i, j), (i + 1, j)))
    for i in range(n + 1):
        for j in range(n):
            if sp[i, j + 1] != sp[i + 1, j + 1]:
                unsat.add(((i, j), (i, j + 1)))
    d, path = dual_geodesic(n, wh, wv, (0, m), (n, m))
    pedges = set()
    for a, b in zip(path[:-1], path[1:]):
        pedges.add((min(a, b), max(a, b)))
    return abs(emin - d) < 1e-9, unsat == pedges, emin, d


def wall_statistics(n, trials, rng, r=2):
    m = n // 2
    hit = 0
    devs, mid = [], []
    for _ in range(trials):
        wh, wv = dual_grid(n, rng)
        _, path = dual_geodesic(n, wh, wv, (0, m), (n, m))
        P = np.array(path)
        if np.any((np.abs(P[:, 0] - n // 2) <= r) & (np.abs(P[:, 1] - m) <= r)):
            hit += 1
        devs.append(np.max(np.abs(P[:, 1] - m)))
        col = P[P[:, 0] == n // 2, 1]
        mid.append(np.min(np.abs(col - m)))
    return hit / trials, float(np.mean(devs)), float(np.mean(mid))


def main():
    rng = np.random.default_rng(20261201)
    print("Part 1: exhaustive enumeration, n = 4 (65536 configurations per instance)")
    inst = 40
    ok_e = ok_s = 0
    for t in range(inst):
        e, s, emin, d = exhaustive_check(4, rng)
        ok_e += e; ok_s += s
        if t < 5:
            print(f"  instance {t}: ground-state energy {emin:.10f}   dual passage time {d:.10f}"
                  f"   energy match {e}   wall = dual geodesic {s}")
    print(f"  energy = dual passage time in {ok_e}/{inst} instances")
    print(f"  unsatisfied set = dual geodesic in {ok_s}/{inst} instances")
    assert ok_e == inst and ok_s == inst

    print()
    print("Part 2: Dobrushin wall in the box {1..n}^2, Exp(1) couplings")
    print("  window = dual vertices within sup-distance 2 of the centre")
    print(f"  {'n':>5} {'trials':>7} {'P(wall meets window)':>22} {'mean max deviation':>20}"
          f" {'/ n^(2/3)':>10} {'mean |height| at mid column':>28}")
    plan = [(16, 2000), (32, 2000), (64, 1000), (128, 400), (256, 150)]
    if len(sys.argv) > 1 and sys.argv[1] == "--quick":
        plan = [(16, 300), (32, 300), (64, 100)]
    for n, trials in plan:
        p, dev, mid = wall_statistics(n, trials, rng)
        print(f"  {n:>5} {trials:>7} {p:>22.4f} {dev:>20.3f} {dev / n ** (2 / 3):>10.3f} {mid:>28.3f}")


if __name__ == "__main__":
    main()
