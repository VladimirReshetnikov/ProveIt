"""Exact values of f_r(N) = max |A|, A subset of {1..N}, with no r distinct
elements having all pairwise gcds equal (Erdos Problem 535), for small N.

Method: 0/1 integer program (one constraint  sum_{a in T} x_a <= r-1  per
gcd-sunflower T), solved with HiGHS through scipy.optimize.milp.  For
N <= BB_MAX the value is cross-checked by an independent exhaustive
branch-and-bound that does not use the integer program.

usage: python3 exact_f.py r N_max out.json [time_limit_seconds_per_instance]
(the JSON file is rewritten after every N, so a run can be interrupted)
"""
import json
import sys
import time

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csr_matrix

from common import gcd_sunflowers, is_gcd_sunflower
from itertools import combinations

BB_MAX = 26


def solve_milp(N, r, tl):
    T = gcd_sunflowers(N, r)
    if not T:
        return N, list(range(1, N + 1)), 0, True
    rows = np.repeat(np.arange(len(T)), r)
    cols = np.array([a - 1 for t in T for a in t])
    A = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(T), N))
    res = milp(
        c=-np.ones(N),
        constraints=LinearConstraint(A, -np.inf, r - 1),
        integrality=np.ones(N),
        bounds=Bounds(0, 1),
        options={"time_limit": tl, "mip_rel_gap": 0.0},
    )
    x = np.round(res.x).astype(int)
    sol = [i + 1 for i in range(N) if x[i]]
    optimal = res.status == 0
    return int(round(-res.fun)), sol, len(T), optimal


def check_free(sol, r):
    return not any(is_gcd_sunflower(T) for T in combinations(sol, r))


def solve_bb(N, r):
    """Exhaustive search, independent of the integer program."""
    best = [0]
    T = gcd_sunflowers(N, r)
    by_max = {}
    for t in T:
        by_max.setdefault(t[-1], []).append(frozenset(t[:-1]))

    def rec(n, chosen, size):
        if size + (N - n + 1) <= best[0]:
            return
        if n > N:
            best[0] = size
            return
        # include n if it completes no sunflower
        if not any(s <= chosen for s in by_max.get(n, ())):
            rec(n + 1, chosen | {n}, size + 1)
        rec(n + 1, chosen, size)

    rec(1, frozenset(), 0)
    return best[0]


if __name__ == "__main__":
    r = int(sys.argv[1])
    Nmax = int(sys.argv[2])
    path = sys.argv[3]
    tl = float(sys.argv[4]) if len(sys.argv) > 4 else 600.0
    out = {"r": r, "values": {}, "witness": {}, "constraints": {}, "proved_optimal": {}}
    for N in range(1, Nmax + 1):
        t0 = time.time()
        v, sol, nc, opt = solve_milp(N, r, tl)
        assert len(sol) == v and check_free(sol, r)
        if N <= BB_MAX:
            assert solve_bb(N, r) == v, (N, r)
        out["values"][N] = v
        out["witness"][N] = sol
        out["constraints"][N] = nc
        out["proved_optimal"][N] = bool(opt)
        with open(path, "w") as fh:
            json.dump(out, fh)
        print(f"r={r} N={N} f={v} constraints={nc} optimal={opt} t={time.time()-t0:.1f}s", file=sys.stderr, flush=True)
