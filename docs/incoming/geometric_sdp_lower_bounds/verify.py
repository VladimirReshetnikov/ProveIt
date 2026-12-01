#!/usr/bin/env python3
"""Exact finite checks for paper.tex (Python 3.10+, standard library only).

These tests check the geometric/combinatorial reductions, not the source PSD
rank theorem or the general SDP duality argument.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial


def matchings(vertices):
    """Enumerate perfect matchings once, as ordered tuples of sorted pairs."""
    vertices = tuple(vertices)
    if not vertices:
        yield ()
        return
    a = vertices[0]
    for i in range(1, len(vertices)):
        b = vertices[i]
        for rest in matchings(vertices[1:i] + vertices[i+1:]):
            yield ((a, b),) + rest


def odd_sets(n):
    for k in range(1, n, 2):
        for v in combinations(range(n), k):
            yield frozenset(v)


def cross(U, M):
    return sum((i in U) != (j in U) for i, j in M)


def line_data(N, A):
    assert N >= 6 and N % 2 == 0 and A >= 1
    m = N // 2
    d = int(m % 2 == 0)
    h1, h2 = m-d, m+d
    D = A*m*m
    S1 = tuple(range(-(h1//2), h1//2+1))
    S2 = tuple(D+i for i in range(-(h2//2), h2//2+1))
    a1, a2 = F(h1+1, 3), F(h2+1, 3)
    C = F(h1*a1+h2*a2, 2)
    lam = D-F(a1+a2, 2)
    assert len(S1) == h1 and len(S2) == h2
    assert len(set(S1+S2)) == N and max(S1) < min(S2)
    assert a1+a2 == F(2*(m+1), 3)
    assert C == F(m*m+m+d*d, 3)
    assert lam > 0 and C + lam/(2*A) <= F(D, A)
    return h1, h2, D, S1, S2, a1, a2, C, lam


def line_min_and_average():
    ncost, navg = 0, 0
    for N in (6, 8, 10):
        for A in (1, 2, 13):
            h1,h2,D,S1,S2,a1,a2,C,lam = line_data(N,A)
            p = S1+S2
            mats = list(matchings(range(N)))
            costs = [sum(abs(p[i]-p[j]) for i,j in M) for M in mats]
            assert min(costs) == D
            assert sum(p[i+1]-p[i] for i in range(0,N,2)) == D
            ncost += len(costs)
            # Average all assignments inside two fixed label clusters, exactly.
            es = tuple(combinations(range(N),2))
            sums = dict.fromkeys(es, 0)
            count = 0
            for l,r in product(permutations(S1), permutations(S2)):
                p2 = l+r
                count += 1
                for i,j in es:
                    sums[i,j] += abs(p2[i]-p2[j])
            assert count == factorial(h1)*factorial(h2)
            avg = {e:F(v,count) for e,v in sums.items()}
            for (i,j),v in avg.items():
                want = a1 if j<h1 else a2 if i>=h1 else D
                assert v == want
                navg += 1
            U = frozenset(range(h1))
            for M in mats:
                assert sum(avg[e] for e in M) == C+lam*cross(U,M)
    print(f"Line optimum: {ncost:,} matching costs checked (N=6,8,10; A=1,2,13).")
    print(f"Line average: {navg:,} exact edge-average checks by full intra-cluster permutations.")


def padded_line_slacks():
    count = 0
    for N in range(6, 20, 2):
        for A in (1, 5, 2**32):
            h1,h2,D,S1,S2,a1,a2,C,lam = line_data(N,A)
            n = h1-1
            pad = tuple((i,i+1) for i in range(n,N,2))
            mats = list(matchings(range(n)))
            for U in odd_sets(n):
                V = U.union(v for e in pad[:(h1-len(U))//2] for v in e)
                assert len(V) == h1
                for M in mats:
                    Mp = M+pad
                    assert cross(V,Mp) == cross(U,M)
                    avgcost = sum(a1 if i in V and j in V else
                                  a2 if i not in V and j not in V else D
                                  for i,j in Mp)
                    assert avgcost == C+lam*cross(U,M)
                    assert (avgcost-C-lam/(2*A))/lam == cross(U,M)-F(1,2*A)
                    count += 1
    print(f"Line padding/slack: {count:,} exact row-column identities (N=6,...,18).")


def tsp_points(n, U):
    """Integer coordinates at twice the manuscript's geometric scale."""
    left, right = [], []
    for i in range(n):
        basis = tuple(4 if i==j else 0 for j in range(n))
        left.append(basis+basis+(3 if i in U else -3,3,3,3))
        right.append(basis+basis+(0,0,0,0))
    return left+right


def tsp_cost(n,U,i,j):
    if i==j:
        return 0
    if (i<n)!=(j<n):
        return 3 if i%n==j%n else 5
    if i<n and ((i in U)!=(j in U)):
        return 5
    return 4


def tour_edges(order):
    return tuple(tuple(sorted((a,b))) for a,b in zip(order,order[1:]+order[:1]))


def canonical_tour(n,M):
    order = []
    for k,(a,b) in enumerate(M):
        order.extend((a,b,b+n,M[(k+1)%len(M)][0]+n))
    assert sorted(order)==list(range(2*n))
    return tour_edges(tuple(order))


def tsp_checks():
    nmetric, nslack, ntour = 0, 0, 0
    for n in (4,6,8):
        mats = list(matchings(range(n)))
        tours = [(M,canonical_tour(n,M)) for M in mats]
        for U in odd_sets(n):
            points=tsp_points(n,U)
            cost={}
            for i,j in combinations(range(2*n),2):
                c=tsp_cost(n,U,i,j)
                sq=sum((a-b)**2 for a,b in zip(points[i],points[j]))
                assert sq == (2*c)**2
                cost[i,j]=c
                nmetric+=1
            best = None
            for M,T in tours:
                actual=sum(cost[e] for e in T)
                assert actual == 7*n+cross(U,M)
                assert actual-(7*n+F(1,2)) == cross(U,M)-F(1,2)
                assert sum(1 for i,j in T if j-i==n)==n
                best=actual if best is None else min(best,actual)
                nslack+=1
            assert best==7*n+1
            if n==4:
                # Enumerate all 7! rooted oriented cycles; orientations repeat.
                for perm in permutations(range(1,2*n)):
                    T=tour_edges((0,)+perm)
                    actual=sum(cost[e] for e in T)
                    v=sum(1 for i,j in T if j-i==n)
                    h=sum(1 for e in T if cost[e]==5)
                    assert actual==8*n-v+h and actual>=7*n+1
                    ntour+=1
    print(f"TSP metric: {nmetric:,} exact squared-distance checks (n=4,6,8).")
    print(f"TSP tours/slack: {nslack:,} canonical row-column identities (n=4,6,8).")
    print(f"TSP optimum: {ntour:,} rooted oriented cycle/row checks for 8 cities.")


if __name__ == '__main__':
    line_min_and_average()
    padded_line_slacks()
    tsp_checks()
    print('PASS: all finite checks completed; no numerical tolerances used.')
