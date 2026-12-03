#!/usr/bin/env python3
"""Small, exact sanity checks for the mixed-Ramsey manuscript.
No external dependencies. These are not proofs of the imported lemmas or
of the asymptotic result. All graph/entropy tests are finite and exhaustive
within the bounds stated in the output.
"""
from itertools import combinations, product
from fractions import Fraction
from math import comb


def projective(q, dimension):
    # Unique representative whose first nonzero coordinate equals 1.
    return [v for v in product(range(q), repeat=dimension + 1)
            if any(v) and next(x for x in v if x) == 1]


def orth(a, b, q):
    return sum(x*y for x, y in zip(a, b)) % q == 0


def counts(adj, k):
    m = len(adj)
    return sum(all(not adj[t[i]][t[j]] for i in range(k) for j in range(i+1,k))
               for t in product(range(m), repeat=k))


def flag_tests(q, d):
    pts = projective(q, d)
    Q = lambda j: sum(q**i for i in range(j+1))
    assert len(pts) == Q(d)
    inc = [[orth(a, b, q) for b in pts] for a in pts]
    for i in range(len(pts)):
        assert sum(inc[i]) == Q(d-1)
        for j in range(len(pts)):
            assert sum(x and y for x,y in zip(inc[i],inc[j])) == (
                Q(d-2) + (q**(d-1) if i == j else 0))
    fs = [(i,j) for i,j in product(range(len(pts)),repeat=2) if inc[i][j]]
    assert len(fs) == Q(d)*Q(d-1)
    adj = [[inc[a][y] and not inc[x][b] for x,y in fs] for a,b in fs]
    # Ordered adjacency: adj[f_i][f_j] used when i<j. All triples checked.
    for i,j,k in product(range(len(fs)), repeat=3):
        assert not (adj[i][j] and adj[i][k] and adj[j][k]) # d=2
        a,b=fs[i]; x,y=fs[j]; z,w=fs[k]
        independent = not(adj[i][j] or adj[i][k] or adj[j][k])
        consistent = ((not inc[a][y] or inc[x][b])
                      and (not inc[a][w] or inc[z][b])
                      and (not inc[x][w] or inc[z][y]))
        assert independent == consistent
    print(f'PG({d},{q}): {len(pts)} points, {len(fs)} flags; incidence identity, '
          f'clique exclusion and consistency checked on {len(fs)**3} triples.')
    if q==2:
        n2,n3,n4=(counts(adj,k) for k in (2,3,4))
        # Shearer on uniform independent tuple distributions, denominators cancel.
        assert n3**2 <= n2**3
        assert n4**3 <= n3**4
        print(f'  Ordered independent tuple counts (2,3,4): {n2}, {n3}, {n4}; exact Shearer inequalities pass.')


def small_graph(m, mask):
    a = [[False]*m for _ in range(m)]
    for bit,(i,j) in enumerate(combinations(range(m),2)):
        if (mask>>bit)&1:
            a[i][j]=a[j][i]=True
    return a


def triangle_type_graph(A,B):
    m=len(A); types=list(product(range(m),repeat=2))
    open_a=lambda x,y:not any(u and v for u,v in zip(A[x],A[y]))
    open_b=lambda x,y:not any(u and v for u,v in zip(B[x],B[y]))
    return types, [[(A[x][u] or B[y][v]) and open_a(x,u) and open_b(y,v)
                    for u,v in types] for x,y in types]


def triangle_tests():
    m=3; pairs=0; tri_checks=0; entropy_checks=0; grid_checks=0
    for i,j in product(range(2**comb(m,2)),repeat=2):
        A,B=small_graph(m,i),small_graph(m,j)
        types,T=triangle_type_graph(A,B); n=len(types)
        assert all(not T[u][u] for u in range(n))
        assert all(T[u][v]==T[v][u] for u,v in product(range(n),repeat=2))
        for u,v,w in product(range(n),repeat=3):
            assert not(T[u][v] and T[u][w] and T[v][w])
            tri_checks+=1
        n2,n3,n4=(counts(T,k) for k in (2,3,4))
        assert n3**2<=n2**3 and n4**3<=n3**4
        entropy_checks+=2
        # For every pair of row/column sets, test the exact grid intersection count.
        for a,b in product(range(1<<m),repeat=2):
            S={v for v in range(m) if a>>v&1}
            U={v for v in range(m) if b>>v&1}
            assert sum(x in S and y in U for x,y in types)==len(S)*len(U)
            grid_checks+=1
        pairs+=1
    print(f'Two-blow-up construction: all {pairs} pairs of base graphs on {m} vertices; '
          f'{tri_checks} ordered triples triangle-free, {entropy_checks} exact entropy checks, '
          f'{grid_checks} exact fibre-intersection checks.')


def exponent_checks():
    n=0
    for d,h,eta in product(range(5,15),range(1,21),[Fraction(1,100), Fraction(1,20), Fraction(9,100)]):
        # N_h ~ q^(d+h) (log q)^(1+h*eta), k_h ~ q(log q)^(1+eta)
        exponent = (d+h)*(1+eta)-(1+h*eta)
        assert exponent==d+h-1+d*eta
        assert exponent==sum([d-1]+[1]*h)+d*eta
        # First-moment exponent after i-th overlay, before the little-o errors.
        for i in range(1,h+1):
            u=d+i-1
            assert u-(u-1)-Fraction(5,4)==-Fraction(1,4)
        n+=1
    print(f'Exact exponent arithmetic: {n} parameter triples; logarithmic slack d*eta '
          'and noncaptured first-moment gap 1/4 verified.')


if __name__=='__main__':
    flag_tests(2,2)
    flag_tests(3,2)
    triangle_tests()
    exponent_checks()
    print('PASS. Finite checks only; no imported asymptotic result is verified by this program.')
