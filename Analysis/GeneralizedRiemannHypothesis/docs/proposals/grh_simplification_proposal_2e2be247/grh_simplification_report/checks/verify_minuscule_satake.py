#!/usr/bin/env python3
"""Exact checks for the minuscule Satake adapter accompanying the symmetrizer.

This checks a finite family of induced affine-Hecke modules using rational
arithmetic. It is not a universal proof or a Lean kernel verification.
The source's p-adic realization remains a separate adapter obligation.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations
import json


def check(n, q, roots):
    q = F(q)
    roots = tuple(map(F, roots))
    perms = tuple(permutations(range(n)))
    pos = {w: j for j, w in enumerate(perms)}
    identity = tuple(range(n))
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
        j = next(j for j in range(n - 1) if length(swap(w, j)) < length(w))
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

    def monomial(subset, a):
        for i in subset:
            a = X(i, a)
        return a

    poincare = sum(q ** length(w) for w in perms)
    spherical = (F(1) / poincare,) * dim

    def project(a):
        coefficient = sum(c * q ** length(w) for c, w in zip(a, perms))
        return scale(coefficient, spherical)

    assert project(spherical) == spherical
    for i in range(n - 1):
        assert T(i, spherical) == scale(q, spherical)

    result = []
    for j in range(n + 1):
        prefix = tuple(range(j))
        averaged_prefix = project(monomial(prefix, spherical))
        elementary = zero
        root_elementary = F(0)
        gaussian_reciprocal = F(0)
        for subset in combinations(range(n), j):
            displacement = sum(s - r for r, s in enumerate(subset))
            coefficient = q ** (-displacement)
            assert project(monomial(subset, spherical)) == scale(coefficient, averaged_prefix)
            elementary = add(elementary, monomial(subset, spherical))
            scalar = F(1)
            for i in subset:
                scalar *= roots[i]
            root_elementary += scalar
            gaussian_reciprocal += coefficient
        gaussian = F(1)
        for r in range(j):
            gaussian *= (q ** (n - r) - 1) / (q ** (j - r) - 1)
        assert gaussian_reciprocal == q ** (-j * (n - j)) * gaussian
        assert elementary == scale(root_elementary, spherical)
        assert elementary == scale(gaussian_reciprocal, averaged_prefix)
        # X_0...X_(j-1) = q^d U_j in the source normalization.
        d = j * n - j * (j + 1) // 2
        normalized_double_coset = scale(gaussian * q ** (-d), averaged_prefix)
        assert elementary == scale(q ** (j * (j - 1) // 2), normalized_double_coset)
        result.append({"j": j, "gaussian": str(gaussian), "subset_identities": len(tuple(combinations(range(n), j)))})
    return {"rank": n, "q": str(q), "roots": list(map(str, roots)), "all_passed": True, "degrees": result}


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
