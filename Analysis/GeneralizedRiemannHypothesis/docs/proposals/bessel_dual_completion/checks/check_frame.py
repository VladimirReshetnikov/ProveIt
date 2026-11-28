#!/usr/bin/env python3
"""Independent exact checks for bessel_frame.py. Run with Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, prod
from pathlib import Path
from random import Random
import json
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from bessel_frame import bessel_frame, verify


def check(condition, label):
    if not condition:
        raise AssertionError(label)
    counts[label] += 1


def nodal(roots):
    """Ascending coefficients, by subsets of roots, independently of the generator."""
    return [(-1)**k * sum((prod(t) for t in combinations(roots, k)), Q(0))
            for k in reversed(range(len(roots)+1))]


def check_grid(left, beta):
    frame = bessel_frame(beta, left)
    check(verify(frame), "generator Gram verifier")
    E, R, C = (frame[name] for name in ("entry", "row_square", "column_square"))
    L = len(left)
    n, d = L//2, L//2-1
    N = 2*d
    labels = frame["columns"]
    check(labels == [f"w{i}" for i in range(d)] + ["I", f"w{d}"] +
          [f"y{j}" for j in range(d)], "column order")
    check(all(v > 0 for v in R+C), "normalizations positive")
    col = {name: tuple(row[k] for row in E) for k, name in enumerate(labels)}
    D = max(1, abs(beta), *map(abs, left), *(abs(beta-a) for a in left))
    check(C[d] == prod(beta-a for a in left) and all(s == 1 for k,s in enumerate(C) if k!=d),
          "target column normalization")
    for i,a in enumerate(left):
        dp = prod(a-b for l,b in enumerate(left) if l!=i)
        check(R[i] == 1 / abs(dp*(a-beta)), "source row normalization")
        check(abs(dp) >= factorial(i)*factorial(L-1-i) >= factorial(n-1)*factorial(n),
              "factorial denominator")
    w = [tuple((a-beta)*a**k for a in left) for k in range(N+1)]
    for k in range(d+1):
        check(w[k] == col[f"w{k}"], "original Krylov flags")
    check(col["I"] == (1,)*L, "original isometry column")

    def gram(x, y):
        return sum(((-1)**i * R[i] * u*v for i,(u,v) in enumerate(zip(x,y))), Q(0))

    # Form z from a single erased-node coefficient, then perform the half
    # correction with its actual signed Gram, without the generator's H_j coefficients.
    p = nodal(left)
    erased = [nodal(left[:i]+left[i+1:]) for i in range(L)]
    z = []
    for j in range(d):
        tail_beta = sum(p[l]*beta**(l-j-1) for l in range(j+1, L+1))
        z.append(tuple(tail_beta-pi[j] for pi in erased))
    for j in range(d):
        for h in range(N+1):
            check(gram(w[h], z[j]) == (h==j), "coefficient duality")
        y = tuple(z[j][i] - sum(gram(z[j],z[k])*w[k][i] for k in range(d))/2
                  for i in range(L))
        check(col[f"y{j}"] == y, "independently corrected dual columns")

    # Inverse frame identity W J_standard W^T = J_left tests the rows; the
    # column scales in each nonzero off-diagonal term are both 1.
    for i in range(L):
        for k in range(L):
            dot = C[d]*E[i][d]*E[k][d] - E[i][d+1]*E[k][d+1]
            dot += sum(E[i][j]*E[k][d+2+j] + E[i][d+2+j]*E[k][j] for j in range(d))
            check((R[i]*dot == (-1)**i) if i==k else dot==0, "inverse frame identity")

    # These are ordinary Euclidean norms of the signed-frame matrix, in contrast
    # to its indefinite Gram. Squaring avoids nonrational roots.
    K_sq = (44*(2*n-1))**2 * D**(4*n-3)
    frobenius_sq = Q(0)
    for i in range(L):
        for k in range(L):
            entry_sq = R[i]*C[k]*E[i][k]**2
            check(entry_sq <= K_sq, "ordinary entry bound")
            frobenius_sq += entry_sq
    for common in (0,3):
        r = L+common
        # A rational b satisfying both D <= b^2 and 8nr <= b.
        b = max(Q(8*n*r), Q(D))
        F_sq = frobenius_sq+common
        check(F_sq <= r**2*K_sq, "full Frobenius bound")
        check(F_sq <= (b**(4*n)-1)**2, "ordinary operator bound via Frobenius")
    counts["configurations"] += 1


counts = Counter()
if __name__ == "__main__":
    # Exhaust small ordered grids with minimal, irregular and boundary gaps.
    for n in (1,2,3):
        for pts in combinations(range(-7,0), 2*n):
            check_grid(tuple(map(Q, reversed(pts))), Q(0))
    # Exercise rational translates, different internal spacings, nonzero right
    # nodes, and larger rank. The right node stays at least one past the left grid.
    rng = Random(20261128)
    for n in range(1,7):
        for trial in range(4):
            shift = Q(trial-1, 3)
            left = tuple(Q(v)+shift for v in reversed(sorted(rng.sample(range(-140,-2), 2*n))))
            beta = Q(trial*3,7)
            check_grid(left,beta)
    # The interface also accepts ordered positive and mixed-sign left grids.
    check_grid((Q(3,2),Q(1,2),Q(-1,2),Q(-3,2)),Q(5,2))
    check_grid((Q(7,3),Q(4,3)),Q(10,3))
    reference = json.loads((ROOT/"checks"/"four_node_frame.json").read_text())
    example = bessel_frame(0,(-2,-3,-4,-5))
    check(json.loads(json.dumps(example, default=str))==reference, "archived four-node example")
    for beta, left in [(-1,(-3,-4)), (0,()), (0,(-1,-3,-7)), (0,(-1,-1)),
                       (0,(-2,-1)), (Q(1,2),(0,-2))]:
        try:
            bessel_frame(beta,left)
        except ValueError:
            check(True, "invalid grid rejected")
        else:
            raise AssertionError("invalid grid was accepted")
    for label in sorted(counts):
        print(f"{label}: {counts[label]}")
    print("PASS; all comparisons use exact rational arithmetic")
