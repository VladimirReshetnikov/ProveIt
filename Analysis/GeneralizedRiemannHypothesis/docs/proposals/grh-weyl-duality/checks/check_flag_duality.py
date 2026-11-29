#!/usr/bin/env python3
"""Exact finite checks of the framed complementary-flag construction.

Python 3 and SymPy. Run from any directory. All arithmetic is over Z or Q.
A determinant-coordinates basis is deliberately changed by a unimodular shear.
The evaluation and principal-minor kernel routines are independent.
"""
from itertools import combinations, product
from random import Random
from math import prod

import sympy as sp


def tableaux(n, heights):
    """Columns have distinct increasing entries; rows weakly increase to the right."""
    assert list(heights) == sorted(heights, reverse=True)
    choices = [tuple(combinations(range(n), h)) for h in heights]
    partial = [()]
    for cols in choices:
        partial = [t + (c,) for t in partial for c in cols
                   if not t or all(a <= b for a, b in zip(t[-1], c))]
    return partial


def evaluation(matrix, basis):
    cache = {}
    def minor(col):
        if col not in cache:
            cache[col] = matrix.extract(col, range(len(col))).det()
        return cache[col]
    return sp.Matrix([prod(minor(col) for col in tab) for tab in basis])


def flag_kernel(left, right, heights):
    """Bilinear evaluation kernel evaluated directly as highestPoly(left.T * right)."""
    matrix = left.T * right
    return prod(matrix[:h, :h].det() for h in heights)


def permutation_frame(p):
    n = len(p)
    return sp.Matrix(n, n, lambda row, col: int(p[row] == col))


def canonical_j(n, basis, opposite):
    """Signed Jacobi-complement action on products of minors in a usual tableau basis."""
    cols = {t: j for j, t in enumerate(opposite)}
    all_rows = set(range(n))
    result = sp.zeros(len(basis), len(opposite))
    for i, tab in enumerate(basis):
        dual = tuple(tuple(sorted(all_rows.difference(col))) for col in reversed(tab))
        parity = sum(len(col) * (len(col) - 1) // 2 + sum(col)
                     + sum(range(n - len(col), n)) for col in tab)
        result[i, cols[dual]] = (-1)**parity
    return result


def sample_gl(n, rng):
    while True:
        a = sp.Matrix(n, n, [rng.randrange(-3, 4) for _ in range(n*n)])
        if a.det() != 0:
            return a


def gram_from_kernel(n, basis, heights, shear, rng):
    sample, columns = [], []
    while len(columns) < len(basis):
        g = sample_gl(n, rng)
        v = shear * evaluation(g, basis)
        columns.append(v)
        # Rank over a prime tests independence there, hence also over Q.
        a = sp.Matrix.hstack(*columns).applyfunc(lambda x: int(x) % 101)
        from sympy.polys.matrices import DomainMatrix
        from sympy import GF
        if DomainMatrix.from_Matrix(a).convert_to(GF(101)).rank() < len(columns):
            columns.pop()
        else:
            sample.append(g)
    inv = sp.Matrix.hstack(*columns).inv()
    values = sp.Matrix([[flag_kernel(g, h, heights) for h in sample] for g in sample])
    gram = inv.T * values * inv
    assert all(a.is_Integer for a in gram)
    return gram


def mixed_block(y, u):
    """C_h(Y,U) with U read in reverse column order."""
    n, h = u.shape
    return y[:, :n-h].row_join(u[:, ::-1]).det()


def check_block_rows():
    rng = Random(6112801)
    trips = total = 0
    for n in range(1, 5):
        y = sample_gl(n, rng)
        z = sample_gl(n, rng)
        singular = z * sp.diag(*([1]*(n-1) + [0]))
        upper = sp.Matrix(n, n, lambda r,c: 0 if r > c else
                          [2, 0, 3, 4][r] if r == c else (r+2*c+1))
        e = sp.eye(n)
        for h in range(n+1):
            w = e[:, ::-1][:, :h]
            lead = y[:n-h, :n-h].det()
            assert mixed_block(y, w) == lead
            # Test all ordered maps {1,...,h} -> {1,...,n}, including repeated
            # entries, together with dense and rank-deficient rectangular blocks.
            matrices = [e[:, list(rows)] if h else sp.zeros(n, 0)
                        for rows in product(range(n), repeat=h)]
            matrices.extend((sp.Matrix(n, h, [rng.randrange(-5, 6) for _ in range(n*h)]),
                             sp.zeros(n, h)))
            for u in matrices:
                # Direct law in GL(Q); all off-diagonal conventions are observable.
                assert mixed_block(y,u) == y.det() * (u.T*y.inv().T*w).det()
                scale = upper[:n-h,:n-h].det()
                for a in (y, singular):
                    # Integer equality and evaluation after independent reduction of
                    # every entry mod 6, where the acting triangular matrix is a nonunit.
                    assert mixed_block(a*upper,u) == scale*mixed_block(a,u)
                    mod = lambda b: b.applyfunc(lambda t: t % 6)
                    assert (mixed_block(mod(mod(a)*mod(upper)), mod(u)) -
                            (scale%6)*mixed_block(mod(a), mod(u))) % 6 == 0
                total += 1
        trips += sum(n**h for h in range(n+1))
    # Check every joint ordered filling, including repeated letters and the two
    # columns with the same height. No source standard-basis convention enters.
    n, e, data = 3, sp.eye(3), {}
    y = sp.Matrix([[1, 2, 3], [2, 0, -1], [1, 1, 2]])
    b = sp.Matrix([[2, 1, 3], [0, 1, 2], [0, 0, 1]])
    assert abs(y.det()) > 0 and b.det() == 2
    for h in (1,2):
        w = e[:, ::-1][:, :h]
        choices = []
        for rows in product(range(n), repeat=h):
            u = e[:,list(rows)]
            choices.append((mixed_block(y,u), mixed_block(y*b,u),
                            (u.T*y.inv().T*w).det()))
        data[h] = choices
    count = nonzero = 0
    for hs in ((2,1,1), (2,2,1)):
        scaling = prod(b[:n-h,:n-h].det() for h in hs)
        for fill in product(*(data[h] for h in hs)):
            v0, vb, vinv = (prod(f[j] for f in fill) for j in range(3))
            assert v0 == y.det()**len(hs)*vinv
            assert vb == scaling*v0 and vb % 6 == (scaling*v0) % 6
            count += 1
            nonzero += int(vb % 6 != 0)
    assert nonzero > 0
    print(f"{count} joint mixed-height fillings passed, {nonzero} with nonzero scaled residue mod 6")
    print(f"mixed blocks: {trips} ordered coordinate maps and {total-trips} rectangular probes passed")


def run():
    check_block_rows()
    rng = Random(61128)
    records = []
    for n, hs, perm in [(3, (2, 1, 1), (1, 0, 2)), (2, (1,), (1, 0))]:
        d, deg = len(hs), sum(hs)
        opp = tuple(n-h for h in reversed(hs))
        bs, bt = tableaux(n, hs), tableaux(n, opp)
        size = len(bs)
        assert len(bt) == size
        # Use distinct integral bases on the two sides. Evaluation vectors transform by L and T.
        L, T = sp.eye(size), sp.eye(size)
        L[0,1], L[1,0], L[1,1] = 1, 1, 2
        T[0,1] = -2
        assert L.det() == T.det() == 1
        G = gram_from_kernel(n, bs, hs, L, rng)
        H = gram_from_kernel(n, bt, opp, T, rng)
        assert not G.is_diagonal() and not H.is_diagonal()
        jc = L * canonical_j(n, bs, bt) * T.inv()
        kc = T * canonical_j(n, bt, bs) * L.inv()
        E, R = permutation_frame(perm), permutation_frame(tuple(reversed(range(n))))
        Erev = E * R
        j = E.det()**(-d) * jc
        k = Erev.det()**(-d) * kc
        assert k*j == sp.eye(size) and j*k == sp.eye(size)
        assert j.T * G * j == H
        assert all(x.is_Integer for x in j) and abs(j.det()) == 1
        assert j != jc  # Both incoming frames are odd and both widths are odd.
        # A held-out pair. The determinant is deliberately neither +1 nor -1.
        u = sp.eye(n)
        u[0,0], u[0,1], u[1,0] = 2, 2, 1
        u[1,1] = 3
        v = sp.eye(n)
        v[0,0], v[0,1], v[1,1] = -3, 2, 1
        if n == 3:
            u[1,2], v[2,1] = 2, -1
        assert u.det() == 4 and v.det() == -3 and u.T*u != sp.eye(n)
        s, t = T * evaluation(u*E, bt), T * evaluation(v*E, bt)
        x, y = L * evaluation(u.inv().T*Erev, bs), L * evaluation(v.inv().T*Erev, bs)
        assert j*s == u.det()**d * x
        assert j*t == v.det()**d * y
        assert (s.T*H*t)[0] == flag_kernel(u*E, v*E, opp)
        assert (x.T*G*y)[0] == flag_kernel(u.inv().T*Erev, v.inv().T*Erev, hs)
        assert (s.T*H*t)[0] == (u.det()*v.det())**d * (x.T*G*y)[0]
        assert (s.T*H*t)[0] != 0
        # Check polynomial clearing also on matrices on the complement of GL.
        for rank in range(n+1):
            diagonal = sp.diag(*([1]*rank + [0]*(n-rank)))
            a = u * diagonal * v
            lhs = a.det()**(deg-d) * j * T * evaluation(a*E, bt)
            rhs = L * evaluation(a.adjugate().T * Erev, bs)
            assert lhs == rhs
        records.append((j,G,H,s,t,x,y,d,u.det(),v.det()))
        print(f"rank {n}, columns {hs}, dimension {size}, width {d}, degree {deg}: passed")

    # One equality on a product group with distinct ranks and determinant weights.
    (j,G,H,s,t,x,y,d,a,b), (k,G2,H2,s2,t2,x2,y2,e,c,f) = records
    kron = sp.kronecker_product
    assert kron(j,k)*kron(s,s2) == a**d*c**e*kron(x,x2)
    assert kron(j,k).T*kron(G,G2)*kron(j,k) == kron(H,H2)
    ds = (a*b)**d * (c*f)**e
    assert (kron(s,s2).T*kron(H,H2)*kron(t,t2))[0] == ds*(kron(x,x2).T*kron(G,G2)*kron(y,y2))[0]
    # Zero-dimensional/empty diagrams have empty products, independent of zero-height columns.
    assert flag_kernel(sp.zeros(0), sp.zeros(0), ()) == 1
    assert flag_kernel(sp.eye(1), 2*sp.eye(1), (0,0,0)) == 1
    print("two-place tensor identity, nonorthogonal Gram matrices, singular ranks and empty cases: passed")


if __name__ == "__main__":
    run()
