"""
Sanity check of Proposition 2.3 (induction through subgroups containing a central involution),
in its Artin-induction form:

    Let G be a finite group and c a central element with c^2 = 1.  Then the characters
    Ind_A^G(psi), with A = <g, c> (g in G) and psi a linear character of the abelian group A,
    span the space of class functions of G.  Each of them takes the value psi(c)*degree at c.

This is a consequence of Artin's induction theorem; the script simply confirms it numerically
for a few groups that occur as Galois groups of totally real / CM fields in the paper.
"""
import itertools, cmath
import numpy as np

def compose(p, q):            # (p*q)(i) = p[q[i]]
    return tuple(p[i] for i in q)
def inverse(p):
    r = [0]*len(p)
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
def closure(gens):
    e = tuple(range(len(gens[0]))); G = {e}; frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = compose(g, x)
                if y not in G: G.add(y); new.append(y)
        frontier = new
    return sorted(G), e

def matrix_group(gens, p):    # subgroup of GL_2(F_p) acting on nonzero vectors
    vecs = [(a, b) for a in range(p) for b in range(p) if (a, b) != (0, 0)]
    idx = {v: i for i, v in enumerate(vecs)}
    perms = []
    for (a, b, c, d) in gens:
        perms.append(tuple(idx[((a*x + b*y) % p, (c*x + d*y) % p)] for (x, y) in vecs))
    return perms

def check(name, gens):
    G, e = closure(gens)
    n = len(G)
    inv = {g: inverse(g) for g in G}
    centre = [z for z in G if all(compose(z, g) == compose(g, z) for g in gens)]
    invol = [z for z in centre if z != e and compose(z, z) == e]
    classes = {}; cls_of = {}
    for g in G:
        if g in cls_of: continue
        orb = {compose(compose(y, g), inv[y]) for y in G}
        k = len(classes); classes[k] = orb
        for x in orb: cls_of[x] = k
    reps = [next(iter(sorted(classes[k]))) for k in range(len(classes))]
    results = []
    for c in ([e] + invol):
        rows = []; ok_sign = True
        seen = set()
        for g in G:
            A = [e]; x = g
            while x != e: A.append(x); x = compose(x, g)
            cyc = list(A); m = len(cyc)
            if c in cyc: Aelts = {a: (i, 0) for i, a in enumerate(cyc)}; twoparts = [0]
            else:
                Aelts = {}
                for i, a in enumerate(cyc):
                    Aelts[a] = (i, 0); Aelts[compose(a, c)] = (i, 1)
                twoparts = [0, 1]
            key = frozenset(Aelts)
            if key in seen: continue
            seen.add(key)
            for k in range(m):
                for eps in twoparts:
                    psi = {a: cmath.exp(2j*cmath.pi*k*i/m) * (-1)**(eps*j) for a, (i, j) in Aelts.items()}
                    row = []
                    for r in reps:
                        s = sum(psi.get(compose(compose(y, r), inv[y]), 0) for y in G) / len(Aelts)
                        row.append(s)
                    rows.append(row)
                    deg = n // len(Aelts)
                    val_c = sum(psi.get(c, 0) for y in G) / len(Aelts)
                    ok_sign &= abs(val_c - psi[c]*deg) < 1e-9
        rank = np.linalg.matrix_rank(np.array(rows), tol=1e-8)
        results.append((c == e, rank, ok_sign))
    print(f"{name:34s} |G|={n:4d} classes={len(classes):2d} central involutions={len(invol)}")
    for is_e, rank, ok in results:
        tag = "c = 1 (totally real case)" if is_e else "c = central involution (CM case)"
        print(f"      {tag:34s}: rank of induced characters = {rank} "
              f"({'= number of classes, OK' if rank == len(classes) else 'FAIL'}); c acts as scalar psi(c): {ok}")
    assert all(r == len(classes) and ok for _, r, ok in results)

check("S3", [(1, 2, 0), (1, 0, 2)])
check("A4", [(1, 2, 0, 3), (1, 0, 3, 2)])
check("Q8  = <i,j> in SL2(F3)", matrix_group([(0, 2, 1, 0), (1, 1, 1, 2)], 3))
check("SL2(F3)  (binary tetrahedral)", matrix_group([(1, 1, 0, 1), (1, 0, 1, 1)], 3))
check("GL2(F3)", matrix_group([(1, 1, 0, 1), (1, 0, 1, 1), (2, 0, 0, 1)], 3))
check("SL2(F5)  (binary icosahedral)", matrix_group([(1, 1, 0, 1), (1, 0, 1, 1)], 5))
print("all checks passed")
