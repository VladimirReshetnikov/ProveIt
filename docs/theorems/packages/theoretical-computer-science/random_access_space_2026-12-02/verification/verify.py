"""Executable checks for the paging theorem.

Run:  python3 verify.py            (about a minute)
      python3 verify.py --quick    (a few seconds)

What is checked (and what is not) is described in ../README.md.  In short:
the reduction proved in the paper (word graph, local maps, uniqueness of the
accepted guess, weights, parameter arithmetic) is exercised on real machines;
the imported evaluation lemma itself is NOT re-proved or tested here.
"""

from __future__ import annotations

import itertools
import math
import random
import sys
import time

from sam import (SAM, Paging, word_ram, tiny_tape_machine, grid_walker,
                 pointer_chase_program, insertion_sort_program, true_records)
from dag import WordGraph, parameters

QUICK = "--quick" in sys.argv
rng = random.Random(20261202)
t_start = time.time()
failures = 0


def check(cond: bool, msg: str):
    global failures
    if not cond:
        failures += 1
        print("   FAILED:", msg)


def direct_outcome(M: SAM):
    cs, _a, _m = M.run()
    return ("done", M.halted(cs[-1]), cs[-1])


# ---------------------------------------------------------------------------
print("== Check 1: the history identity, literally, as a sum over all Y in {0,1}^g (char 2)")
# For every history vertex we enumerate ALL bit patterns Y, evaluate every
# predicate, and form  sum_Y  G_Y(h) * prod_B P_{Y,B}(h, a_B)  over GF(2),
# including the augmentation coordinate.  The record decoding is not
# injective (clamped time stamps), so this also tests that the predicates
# compare bit patterns.
cases = []
for seed in range(6 if QUICK else 28):
    cases.append(dict(seed=seed, states=2, T=6, q=2, E=4, k=2))
for seed in range(2 if QUICK else 10):
    cases.append(dict(seed=100 + seed, states=2, T=6, q=1, E=4, k=2))
for seed in range(2 if QUICK else 8):
    cases.append(dict(seed=200 + seed, states=2, T=13, q=2, E=3, k=1))
for seed in range(1 if QUICK else 5):
    cases.append(dict(seed=300 + seed, states=3, T=5, q=2, E=2, k=2))
n_vertices = n_patterns = 0
for cs_ in cases:
    M = tiny_tape_machine(cs_["T"], cs_["seed"], cells=4, states=cs_["states"],
                          tape_init=[(cs_["seed"] >> i) & 1 for i in range(4)])
    P = Paging.aligned(M.A, cs_["q"])
    recs, V, _ = true_records(M, P, 0)
    for cap_ok in (True, False):
        nE = -(-V // cs_["E"]) if cap_ok else max(1, (V - 1) // cs_["E"])
        W = WordGraph(M, P, cs_["E"], cs_["k"], nE)
        Hs, As, _recs, V2 = W.semantic()
        H, A, counts = W.evaluate("exhaustive")
        n_vertices += len(counts)
        n_patterns += len(counts) * (1 << W.g)
        check(all(c == 1 for c in counts), f"accepted-count != 1 in {cs_}: {counts}")
        check(H == Hs and A == As, f"word values differ from semantics in {cs_}")
        out = W.outcome_from(H[(nE - 1, W.R)])
        if nE * cs_["E"] >= V:
            check(out == direct_outcome(M), f"outcome mismatch {cs_}")
        else:
            check(out == ("cap exceeded",), f"cap not reported {cs_}")
print(f"   {len(cases)} machines x 2 caps, {n_vertices} history vertices, "
      f"{n_patterns} patterns Y enumerated; exactly one accepted at every vertex")

# negative control: a predicate that compares DECODED records is wrong
bad_vertices = total_vertices = 0
for cs_ in cases[:6]:
    M = tiny_tape_machine(cs_["T"], cs_["seed"], cells=4, states=cs_["states"],
                          tape_init=[(cs_["seed"] >> i) & 1 for i in range(4)])
    P = Paging.aligned(M.A, cs_["q"])
    recs, V, _ = true_records(M, P, 0)
    nE = -(-V // cs_["E"]) + 1                      # one extra epoch of final records
    W = WordGraph(M, P, cs_["E"], cs_["k"], nE, compare_decoded=True)
    _H, _A, counts = W.evaluate("exhaustive")
    total_vertices += len(counts)
    bad_vertices += sum(c != 1 for c in counts)
check(bad_vertices > 0, "negative control did not trigger")
print(f"   negative control (compare decoded records instead of bit strings): "
      f"uniqueness fails at {bad_vertices} of {total_vertices} vertices, as expected")

# ---------------------------------------------------------------------------
print("== Check 2: word RAMs; evaluation from base words and local maps only")
ram_cases = []
perm = list(range(2, 32)); rng.shuffle(perm)
mem = [0, 0] + [perm[(i + 1) % len(perm)] for i in range(30)]
# make M[p] a single cycle through cells 2..31
cyc = [0] * 32
for i in range(len(perm)):
    cyc[perm[i]] = perm[(i + 1) % len(perm)]
ram_cases.append(("pointer-chase", word_ram(pointer_chase_program(25), w=5, nreg=6,
                                            T=180, memory=cyc, name="chase")))
data = [rng.randrange(32) for _ in range(9)]
ram_cases.append(("insertion-sort", word_ram(insertion_sort_program(9, 4), w=5, nreg=8,
                                             T=700 if not QUICK else 400,
                                             memory=[0, 0, 0, 0] + data, name="sort")))
ram_cases.append(("sort-short-cap", word_ram(insertion_sort_program(9, 4), w=5, nreg=8,
                                             T=150, memory=[0, 0, 0, 0] + data, name="sort150")))
mut_total = mut_rejected = 0
for name, M in ram_cases:
    cs, addrs, memf = M.run()
    if name == "insertion-sort":
        final = [memf.get(a, M.init_cell(a)) for a in range(4, 13)]
        check(final == sorted(data) and M.halted(cs[-1]), "sorting program did not sort")
    for q in (1, 4, 16):
        P = Paging.aligned(M.A, q)
        recs, V, _ = true_records(M, P, 0)
        for (E, k) in ((6, 2), (12, 3), (20, 4)):
            for frac in (1.0, 0.5):
                nE = max(1, math.ceil(V * frac / E))
                W = WordGraph(M, P, E, k, nE)
                Hs, As, _r, _V = W.semantic()
                H, A, _ = W.evaluate("forced")
                check(H == Hs and A == As, f"{name}: words != semantics (q={q},E={E},k={k})")
                out = W.outcome_from(H[(nE - 1, W.R)])
                if nE * E >= V:
                    check(out == direct_outcome(M), f"{name}: outcome mismatch")
                else:
                    check(out == ("cap exceeded",), f"{name}: cap not reported")
                # mutation tests: every perturbed guess must be rejected by some page
                for _ in range(6 if QUICK else 25):
                    e = rng.randrange(nE); j = rng.randrange(1, W.R + 1)
                    h = Hs[(e, j - 1)]
                    pages = {B: As[(e, B)] for B in range(P.N)}
                    Ytrue = W.join_Y(list(Hs[(e, j)][(j - 1) * k + 1: j * k + 1]))
                    check(all(W.Pred(j, B, Ytrue, h, pages[B]) for B in range(P.N)),
                          "true guess rejected")
                    kind = rng.randrange(3)
                    if kind == 0:      # flip one bit
                        Y = Ytrue ^ (1 << rng.randrange(W.g))
                    elif kind == 1:    # replace one record by another genuine record
                        ys = W.split_Y(Ytrue); i = rng.randrange(k)
                        ys[i] = rng.choice(_r); Y = W.join_Y(ys)
                    else:              # random pattern
                        Y = rng.getrandbits(W.g)
                    if Y == Ytrue:
                        continue
                    mut_total += 1
                    if not all(W.Pred(j, B, Y, h, pages[B]) for B in range(P.N)):
                        mut_rejected += 1
    # the parameter choice of Theorem 4.1, with single-cell pages and Vhat = T
    P = Paging.aligned(M.A, 1)
    for mult in (6, 13, 40):
        d = mult * M.sigma
        m, k, R, E, nE = parameters(d, M.sigma, M.T)
        W = WordGraph(M, P, E, k, nE)
        H, A, _ = W.evaluate("forced")
        Hs, As, _r2, _V2 = W.semantic()
        check(H == Hs and A == As, f"{name}: theorem parameters, words != semantics")
        check(W.outcome_from(H[(nE - 1, W.R)]) == direct_outcome(M),
              f"{name}: theorem parameters, outcome mismatch")
        check((E + 1) * M.sigma <= d and W.g <= d and W.max_weight() == W.weight_closed_form(),
              f"{name}: theorem parameters, widths or weight")
    print(f"   {name:15s} T={M.T:4d} sigma={M.sigma:3d}  ok")
check(mut_rejected == mut_total, f"{mut_total - mut_rejected} wrong guesses accepted")
print(f"   {mut_total} perturbed guesses, {mut_rejected} rejected")

# ---------------------------------------------------------------------------
print("== Check 3: weights.  Exact longest weighted path equals nE*(R+g+1)-1; and the")
print("            parameter arithmetic of Theorem 4.1")
worst = 0.0
for nE, R, k, sigma in itertools.product((1, 2, 3, 7, 40), (1, 2, 5, 17), (1, 2, 6), (7, 20, 55)):
    class _M:  # only sigma is needed for the weights
        pass
    W = WordGraph.__new__(WordGraph)
    W.nE, W.R, W.k, W.E, W.g = nE, R, k, R * k, k * sigma
    exact, bound = W.max_weight(), W.weight_bound()
    check(exact <= bound, f"weight bound violated nE={nE} R={R} k={k} sigma={sigma}")
    check(exact == nE * (R + W.g + 1) - 1, "closed form of the exact weight")
    worst = max(worst, exact / bound)
print(f"   closed form confirmed on the grid (exact/[nE(R+g+2)] at most {worst:.3f})")
bad = 0
for sigma in (8, 20, 64, 200):
    for d in [6 * sigma, 7 * sigma + 3, 9 * sigma + 1, 50 * sigma, 1000 * sigma + 7, 10 ** 6]:
        for Vhat in (1, 2, 17, 10 ** 3, 10 ** 6, 10 ** 9):
            m, k, R, E, nE = parameters(d, sigma, Vhat)
            ok = ((E + 1) * sigma <= d and k * sigma <= d and E >= m / 2 and nE * E >= Vhat
                  and nE * (R + k * sigma + 1) - 1
                  <= 6 * sigma ** 1.5 * Vhat / math.sqrt(d) + 2 * math.sqrt(sigma * d) + 1e-9)
            bad += not ok
check(bad == 0, f"{bad} parameter inequalities failed")
print("   (E+1)sigma <= d, k sigma <= d, E >= m/2, nE E >= Vhat and")
print("   W <= 6 sigma^1.5 Vhat/sqrt(d) + 2 sqrt(sigma d): all hold on the grid")

# ---------------------------------------------------------------------------
print("== Check 4: the shift lemma in dimension two (single head on Z^2)")
T = 4000 if QUICK else 20000
moves = [rng.choice(((1, 0), (-1, 0), (0, 1), (0, -1))) for _ in range(T)]
# biased walk as well, to have an anisotropic instance
moves2 = [rng.choice(((1, 0), (1, 0), (1, 0), (0, 1), (-1, 0))) for _ in range(T)]
for label, mv in (("uniform", moves), ("biased", moves2)):
    pos = [(0, 0)]
    for dx, dy in mv:
        pos.append((pos[-1][0] + dx, pos[-1][1] + dy))
    for b in (5, 16, 40):
        best = None
        colsum = [0] * b
        rowsum = [0] * b
        for ox in range(b):
            for oy in range(b):
                pages = [((x - ox) // b, (y - oy) // b) for x, y in pos[:-1]]
                sw = sum(pages[t] != pages[t - 1] for t in range(1, T))
                best = sw if best is None else min(best, sw)
        check(best <= T // b, f"shift lemma violated: {best} > {T // b}")
        print(f"   {label:8s} T={T} b={b:3d}: best offset has {best:5d} page switches "
              f"<= T/b = {T // b}")

# ---------------------------------------------------------------------------
print("== Check 5: exponents.  Balance of  d + V/sqrt(d)  (logarithmic factors dropped)")
print("   model                                   V       d        space exponent   earlier")
rows = [("word RAM, pointer machines", "T", None)]
for D in range(1, 7):
    rows.append((f"single head, dimension {D}", "T/b", D))
print(f"   {'word RAM / any single-access machine':38s} T       T^(2/3)  2/3 = {2/3:.4f}     1 (up to logs)")
for D in range(1, 7):
    # d = b^D, V = T/b:  b^D = T / b^(1+D/2)  =>  b = T^(2/(3D+2))
    expo = 2 * D / (3 * D + 2)
    # numeric confirmation by a scan over beta, b = T^beta
    best = min(max(D * beta, 1 - beta - D * beta / 2)
               for beta in [i / 200000 for i in range(1, 100000)])
    check(abs(best - expo) < 1e-4, "balance exponent")
    print(f"   {'single head, dimension ' + str(D):38s} T/b     b^{D}      "
          f"{2 * D}/{3 * D + 2} = {expo:.4f}   {1 - 1 / (D + 1):.4f} = 1-1/(D+1)")
print("   ('earlier' = exponent of the multitape D-dimensional bound of Williams 2025;")
print("    for D = 1 the one-tape bound 2/5 of the imported manuscript is recovered.)")

# ---------------------------------------------------------------------------
print("== Check 6: toy register procedure for the imported lemma (see catalytic_toy.py)")
import catalytic_toy
try:
    catalytic_toy.main(QUICK)
except AssertionError as exc:                      # pragma: no cover
    failures += 1
    print("   FAILED:", exc)

print()
print(f"elapsed {time.time() - t_start:.1f}s;  failures: {failures}")
sys.exit(1 if failures else 0)
