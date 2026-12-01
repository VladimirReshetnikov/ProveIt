"""Checks of the lower-bound constructions and of the product lemma.

1. Block-transversal family (r-1)^k: sunflower-free; the corresponding
   squarefree integers contain no r elements with equal pairwise gcd.
2. Product lemma (Lemma 2.4): products of uniform sunflower-free families
   on disjoint ground sets are sunflower-free -- tested on the two-triangle
   family (M_3(2) = 6) and on random sunflower-free families.
3. Non-uniform products can fail (the example of Remark 2.5).
4. The lower-bound numbers of Section 4: size and largest element of the
   construction, and the ratio  log(size) * loglog N / log N.
"""
import json
import random
import sys
from itertools import combinations, product
from math import log, prod

from common import is_gcd_sunflower, is_set_sunflower, primes_up_to

P = primes_up_to(10 ** 6)
res = {}


def sunflower_free(fam, r):
    fam = list(fam)
    return not any(is_set_sunflower(T) for T in combinations(fam, r))


def product_family(F1, F2):
    """F1, F2 on disjoint ground sets (we tag elements to force this)."""
    return [frozenset((0, a) for a in A) | frozenset((1, b) for b in B) for A in F1 for B in F2]


# 1. block-transversal construction
blk = {}
for r, kmax in ((3, 7), (4, 4), (5, 3)):
    for k in range(1, kmax + 1):
        blocks = [P[i * (r - 1) : (i + 1) * (r - 1)] for i in range(k)]
        nums = sorted(prod(c) for c in product(*blocks))
        assert len(set(nums)) == (r - 1) ** k
        assert not any(is_gcd_sunflower(T) for T in combinations(nums, r))
        blk[f"r{r}_k{k}"] = {"size": len(nums), "max_element": nums[-1]}
res["block_construction"] = blk

# 2. product lemma
tri = [frozenset(e) for e in ((1, 2), (2, 3), (1, 3), (4, 5), (5, 6), (4, 6))]
assert sunflower_free(tri, 3)
F2 = product_family(tri, tri)
assert len(set(F2)) == 36 and sunflower_free(F2, 3)
F3 = product_family(F2, tri)
assert len(set(F3)) == 216 and sunflower_free(F3, 3)
res["two_triangle_powers_sunflower_free"] = [6, 36, 216]

random.seed(20261201)
tested = 0
for _ in range(300):
    r = random.choice((3, 4))
    k1, k2 = random.choice((1, 2, 3)), random.choice((1, 2))
    fams = []
    for k in (k1, k2):
        ground = range(random.randint(k + 1, k + 5))
        allsets = [frozenset(c) for c in combinations(ground, k)]
        random.shuffle(allsets)
        F = []
        for A in allsets:  # greedy maximal sunflower-free family
            if not any(is_set_sunflower(T + (A,)) for T in combinations(F, r - 1)):
                F.append(A)
        fams.append(F)
    PF = product_family(*fams)
    if len(PF) <= 60:
        assert len(set(PF)) == len(fams[0]) * len(fams[1])
        assert sunflower_free(PF, r)
        tested += 1
res["random_products_tested"] = tested

# 3. non-uniform products can contain sunflowers
G1 = [frozenset({1}), frozenset({1, 2})]  # no 3-sunflower (only two sets)
G2 = [frozenset({7}), frozenset({7, 8})]  # no 3-sunflower either
PG = product_family(G1, G2)
assert not sunflower_free(PG, 3)
res["nonuniform_product_counterexample"] = True

# 4. the numbers of Section 4 (fixed k0 = 1, i.e. blocks; and k0 = 2, r = 3)
rows = []
for r in (3, 4, 6, 10):
    for t in (5, 10, 20, 50, 100, 200, 400, 1000):
        G = t * (r - 1)
        logN = t * log(P[G - 1])  # every element is <= p_G^t
        size_log = t * log(r - 1)
        rows.append({"r": r, "k0": 1, "t": t, "log10_N_bound": logN / log(10),
                     "ratio": size_log * log(logN) / logN, "target_lower": log(r - 1)})
for t in (5, 10, 20, 50, 100, 200, 400, 1000):
    G = 6 * t
    logN = 2 * t * log(P[G - 1])
    size_log = t * log(6)
    rows.append({"r": 3, "k0": 2, "t": t, "log10_N_bound": logN / log(10),
                 "ratio": size_log * log(logN) / logN, "target_lower": log(6) / 2})
res["section4_table"] = rows
json.dump(res, sys.stdout, indent=1)
print()
