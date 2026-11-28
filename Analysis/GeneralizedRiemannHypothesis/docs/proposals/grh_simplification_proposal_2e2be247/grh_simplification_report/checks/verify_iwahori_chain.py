#!/usr/bin/env python3
"""Exact affine-Hecke chain checks. Not a universal proof or a Lean build."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations
import json


def check(rank, q, roots):
    q = F(q)
    roots = tuple(map(F, roots))
    perms = tuple(permutations(range(rank)))
    pos = {w: j for j, w in enumerate(perms)}
    identity = tuple(range(rank))
    dim = len(perms)
    zero = (F(0),) * dim

    def add(a, b):
        return tuple(x + y for x, y in zip(a, b))

    def scale(c, a):
        return tuple(c * x for x in a)

    def basis(w):
        return tuple(F(j == pos[w]) for j in range(dim))

    def swap(w, i):
        return tuple(i + 1 if a == i else i if a == i + 1 else a for a in w)

    @cache
    def length(w):
        return sum(a > b for j, a in enumerate(w) for b in w[j + 1:])

    @cache
    def T_basis(i, w):
        sw = swap(w, i)
        if length(sw) > length(w):
            return basis(sw)
        return add(scale(q, basis(sw)), scale(q - 1, basis(w)))

    def T(i, a):
        out = zero
        for c, w in zip(a, perms):
            if c:
                out = add(out, scale(c, T_basis(i, w)))
        return out

    @cache
    def X_basis(i, w):
        if w == identity:
            return scale(roots[i], basis(w))
        j = next(j for j in range(rank - 1) if length(swap(w, j)) < length(w))
        w0 = swap(w, j)
        si = j + 1 if i == j else j if i == j + 1 else i
        out = T(j, X_basis(si, w0))
        if i in (j, j + 1):
            out = add(out, scale((q - 1) * (1 if i == j else -1), X_basis(j, w0)))
        return out

    def X(i, a):
        out = zero
        for c, w in zip(a, perms):
            if c:
                out = add(out, scale(c, X_basis(i, w)))
        return out

    descending = sorted(perms, key=length, reverse=True)

    def Uinv(a):
        remainder = a
        out = [F(0)] * dim
        for w in descending:
            diagonal = X_basis(0, w)[pos[w]]
            assert diagonal
            coefficient = remainder[pos[w]] / diagonal
            out[pos[w]] = coefficient
            remainder = add(remainder, scale(-coefficient, X_basis(0, w)))
        assert remainder == zero
        return tuple(out)

    def word(indices, a):
        for i in reversed(tuple(indices)):
            a = T(i, a)
        return a

    @cache
    def reduced_word(w):
        if w == identity:
            return ()
        j = next(j for j in range(rank - 1) if length(swap(w, j)) < length(w))
        return (j,) + reduced_word(swap(w, j))

    poincare = sum(q ** length(w) for w in perms)
    spherical = (F(1) / poincare,) * dim

    def project(a):
        return scale(sum(c * q ** length(w) for c, w in zip(a, perms)), spherical)

    tail_perms = tuple(w for w in perms if w[0] == 0)
    tail_poincare = sum(q ** length(w) for w in tail_perms)

    def project_tail(a):
        out = zero
        for w in tail_perms:
            out = add(out, word(reduced_word(w), a))
        return scale(1 / tail_poincare, out)

    forward_word = tuple(range(rank - 1))

    def gram(a):
        return word(forward_word + tuple(reversed(forward_word)), a)

    def Ustar(a):
        # U=X_0=T_0...T_(N-2) Omega, so U*=U^-1 (T_w T_w^*).
        return Uinv(gram(a))

    beta = q ** (rank - 1) / q
    gram_count = 0
    # These projections span the full tail-fixed subspace in the regular module.
    for w in perms:
        y = project_tail(basis(w))
        assert gram(y) == scale(beta, add(y, scale(q ** rank - 1, project(y))))
        gram_count += 1

    def elementary(indices, j, a):
        out = zero
        for subset in combinations(tuple(indices), j):
            term = a
            for i in subset:
                term = X(i, term)
            out = add(out, term)
        return out

    def eigenvalue(j):
        value = F(0)
        for subset in combinations(roots, j):
            term = F(1)
            for a in subset:
                term *= a
            value += term
        return q ** (-j * (j - 1) // 2) * value

    chains = [scale(q ** (-j * (j - 1) // 2), elementary(range(1, rank), j, spherical))
              for j in range(rank + 2)]
    assert chains[0] == spherical
    assert chains[rank] == zero
    assert eigenvalue(0) == 1
    assert eigenvalue(rank) != 0
    forward_count = adjoint_count = projection_count = 0
    for j in range(rank + 1):
        assert X(0, chains[j]) == scale(q ** j, add(scale(eigenvalue(j + 1), spherical), scale(-1, chains[j + 1])))
        forward_count += 1
    for j in range(rank + 1):
        ratio = (q ** (rank - j) - 1) / (q ** rank - 1)
        assert project(chains[j]) == scale(ratio * eigenvalue(j), spherical)
        projection_count += 1
    assert Ustar(spherical) == scale(q ** (rank - 1) / eigenvalue(rank), chains[rank - 1])
    assert X(0, Ustar(spherical)) == scale(q ** (2 * rank - 2), spherical)
    for j in range(1, rank):
        rhs = add(scale(q ** (-j) * eigenvalue(j), Ustar(spherical)), scale(-q ** (rank - 1 - j), chains[j - 1]))
        assert Ustar(chains[j]) == rhs
        adjoint_count += 1
    return {"rank": rank, "q": str(q), "roots": list(map(str, roots)), "all_passed": True,
            "gram_spanning_checks": gram_count, "forward_recurrences": forward_count,
            "adjoint_recurrences": adjoint_count, "projection_formulas": projection_count,
            "endpoint_checks": 6}


if __name__ == "__main__":
    reports = []
    for n in range(1, 5):
        for q in (F(2), F(3), F(5, 2)):
            for roots in (
                tuple(range(n, 0, -1)),
                (F(3, 2),) * n,
                tuple(q ** i for i in range(n)),
                tuple((-1) ** i * (i + 1) for i in range(n)),
                tuple(q ** (-i) for i in range(n)),
            ):
                reports.append(check(n, q, roots))
    print(json.dumps({"case_count": len(reports), "all_passed": True, "cases": reports}, indent=2))
