"""Consistency check of Theorem 1.5 (G_r(k) = M_r(k)) for k = 2:
the largest gcd-sunflower-free set of integers n with Omega(n) <= 2 all of
whose prime factors are among the first 8 primes (45 integers).
Expected: 6 = M_3(2) for r = 3 and 10 = M_4(2) for r = 4."""
import json, sys
import numpy as np
from itertools import combinations
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csr_matrix
from math import gcd
from common import big_omega, gcd_sunflowers, is_gcd_sunflower

out = {}
for r in (3, 4):
    P8 = [2, 3, 5, 7, 11, 13, 17, 19]
    U = sorted({1} | set(P8) | {p * q for p in P8 for q in P8})
    idx = {n: i for i, n in enumerate(U)}
    T = []

    def ext(cur, start):  # r-subsets of U with all pairwise gcds equal
        if len(cur) == r:
            T.append(tuple(cur)); return
        for i in range(start, len(U)):
            n = U[i]
            if len(cur) < 2 or all(gcd(n, c) == gcd(cur[0], cur[1]) for c in cur):
                ext(cur + [n], i + 1)
    ext([], 0)
    rows = np.repeat(np.arange(len(T)), r)
    cols = np.array([idx[a] for t in T for a in t])
    A = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(T), len(U)))
    res = milp(c=-np.ones(len(U)), constraints=LinearConstraint(A, -np.inf, r - 1),
               integrality=np.ones(len(U)), bounds=Bounds(0, 1), options={"mip_rel_gap": 0.0})
    sol = [U[i] for i in range(len(U)) if round(res.x[i])]
    assert res.status == 0 and not any(is_gcd_sunflower(t) for t in combinations(sol, r))
    out[f"r{r}"] = {"universe": len(U), "constraints": len(T), "optimum": len(sol), "witness": sol}
json.dump(out, sys.stdout, indent=1); print()
