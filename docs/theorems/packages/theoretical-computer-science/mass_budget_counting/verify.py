#!/usr/bin/env python3
"""Small-instance verification of incidence-mass compression.

This is a reference contraction by sparse local tensor tables and joins, NOT the
fast Boolean tensor-contraction algorithm assumed in the paper. All arithmetic
here is exact Python integer arithmetic. Standard library only.
"""
from collections import Counter
from itertools import product, combinations
from math import comb, factorial, prod
import random


def ncomp(m, a):
    assert m >= 0 and a >= 0
    return comb(m+a-1, a) if m else int(a == 0)


def rank_comp(v):
    """Lexicographic rank among vectors of same length and sum."""
    a, m, rank = sum(v), len(v), 0
    for i, x in enumerate(v):
        assert 0 <= x <= a
        for t in range(x):
            rank += ncomp(m-i-1, a-t)
        a -= x
    assert a == 0
    return rank


def unrank_comp(m, a, rank):
    if not 0 <= rank < ncomp(m, a):
        raise ValueError('invalid or padded composition rank')
    v = []
    for i in range(m):
        for t in range(a+1):
            c = ncomp(m-i-1, a-t)
            if rank < c:
                v.append(t)
                a -= t
                break
            rank -= c
        else:
            raise AssertionError('unrank failed')
    assert a == 0 and rank == 0
    return tuple(v)


def next_fit(items, weights, B):
    out, cur, load = [], [], 0
    for i in items:
        w = weights[i]
        assert 0 < w <= B
        if cur and load + w > B:
            out.append(tuple(cur))
            cur, load = [], 0
        cur.append(i)
        load += w
    if cur:
        out.append(tuple(cur))
    return out


def convolve(a, b):
    out = Counter()
    for x, nx in a.items():
        for y, ny in b.items():
            out[x+y] += nx*ny
    return out


def normalize(A, b, S, bounds):
    """Original column indices retained; return active, effective ranges, factor."""
    nr, nc = len(A), len(bounds)
    assert nr == len(b) == len(S) and all(len(row) == nc for row in A)
    assert all(x >= 0 for row in A for x in row)
    active, ranges, factor = [], {}, 1
    for j, (lo, hi) in enumerate(bounds):
        support = [i for i in range(nr) if A[i][j]]
        if not support:
            assert hi is not None
            factor *= max(0, hi-lo+1)
            continue
        cap = min(b[i]//A[i][j] for i in support)
        hi = cap if hi is None else min(hi, cap)
        if hi < lo:
            return [], {}, 0
        if hi > 0:
            active.append(j)
            ranges[j] = range(lo, hi+1)
    return active, ranges, factor


def g(x, mode):
    return x if mode == 'mass' else int(x > 0) if mode == 'support' else 0


def direct(A, b, S, bounds, mode='mass'):
    active, ranges, factor = normalize(A, b, S, bounds)
    ans = Counter()
    if not factor:
        return ans
    for vals in product(*(ranges[j] for j in active)):
        if all(sum(A[i][j]*x for j, x in zip(active, vals)) in S[i]
               for i in range(len(A))):
            ans[sum(g(x, mode) for x in vals)] += factor
    return ans


def raw_direct(A, b, S, bounds, mode='mass'):
    """Independent brute force; does not use normalize()."""
    K, nr, nc = sum(b), len(A), len(bounds)
    zero = [all(A[i][j] == 0 for i in range(nr)) for j in range(nc)]
    ranges = [range(lo, (K if hi is None else hi)+1) for lo, hi in bounds]
    out = Counter()
    for vals in product(*ranges):
        if all(sum(A[i][j]*vals[j] for j in range(nc)) in S[i] for i in range(nr)):
            out[sum(g(vals[j], mode) for j in range(nc) if not zero[j])] += 1
    return out


def branches(heavy, ranges, support, K, B):
    """Disjoint enumeration of positive heavy columns and multiplicities."""
    forced = {j for j in heavy if 0 not in ranges[j]}
    for size in range(min(len(heavy), K//(B+1))+1):
        for chosen in combinations(heavy, size):
            if not forced.issubset(chosen):
                continue
            choices = [tuple(x for x in ranges[j] if x > 0) for j in chosen]
            for vals in product(*choices):
                if sum(support[j]*x for j, x in zip(chosen, vals)) <= K:
                    yield dict(zip(chosen, vals))


def compressed(A, b, S, bounds, B, mode='mass', stats=None):
    """Sparse-table realization of branch/metadata/rank contraction identity.

    For a column block, aggregate every local assignment by the pair
    (composition masses/ranks on light row pools, heavy-row partial sums).
    Joining these sparse tables is equivalent to enumerating all records and
    all valid wire assignments, expanding each column tensor's local sum.
    It skips zero entries. Row tests decode ranks independently.
    """
    active, ranges, factor = normalize(A, b, S, bounds)
    if not factor:
        return Counter()
    nr, K = len(A), sum(b)
    # A constant row must allow zero. Keeping it out also permits B=1 tests.
    rows = [i for i in range(nr) if any(A[i][j] for j in active)]
    if any(0 not in S[i] for i in range(nr) if i not in rows):
        return Counter()
    support = {j: sum(A[i][j] > 0 for i in rows) for j in active}
    Hrow = [i for i in rows if b[i] > B]
    Hcol = [j for j in active if support[j] > B]
    R = next_fit([i for i in rows if i not in Hrow], dict(enumerate(b)), B)
    C = next_fit([j for j in active if j not in Hcol], support, B)
    pools = [[tuple((i,j) for i in ri for j in cj if A[i][j]) for ri in R] for cj in C]
    ans = Counter()
    if stats is not None:
        stats['heavy_row_cases'] += bool(Hrow)
        stats['heavy_col_cases'] += bool(Hcol)
        stats['multi_block_cases'] += len(R) > 1 and len(C) > 1
    for H in branches(Hcol, ranges, support, K, B):
        offsets = [sum(A[i][j]*x for j,x in H.items()) for i in range(nr)]
        if any(x > cap for x,cap in zip(offsets,b)):
            continue
        if stats is not None:
            stats['branches'] += 1
        tables = []
        for cj, cpools in zip(C, pools):
            tab = {}
            for vals in product(*(ranges[j] for j in cj)):
                v = dict(zip(cj,vals))
                enc = []
                for pool in cpools:
                    comp = tuple(v[j] for i,j in pool)
                    mass = sum(comp)
                    enc.append((mass,rank_comp(comp)))
                heavy = tuple(sum(A[i][j]*v[j] for j in cj) for i in Hrow)
                if any(x > b[i] for x,i in zip(heavy,Hrow)):
                    continue
                key = (tuple(enc),heavy)
                if key not in tab:
                    tab[key] = Counter()
                elif stats is not None:
                    stats['local_collisions'] += 1
                tab[key][sum(g(x,mode) for x in vals)] += 1
            tables.append(tab)
        for joined in product(*(tuple(t.items()) for t in tables)):
            keys = [key for key,p in joined]
            if any(offsets[i]+sum(key[1][h] for key in keys) not in S[i]
                   for h,i in enumerate(Hrow)):
                continue
            weighted = offsets.copy()
            okay = True
            total_rank_bits, total_mass, pool_sizes = 0, 0, 0
            for a, ri in enumerate(R):
                if sum(key[0][a][0] for key in keys) > sum(b[i] for i in ri):
                    okay = False
                    break
                for c,key in enumerate(keys):
                    mass, rank = key[0][a]
                    pool = pools[c][a]
                    v = unrank_comp(len(pool), mass, rank)
                    assert rank_comp(v) == rank
                    total_rank_bits += (ncomp(len(pool),mass)-1).bit_length()
                    total_mass += mass
                    pool_sizes += len(pool)
                    for (i,j),t in zip(pool,v):
                        weighted[i] += A[i][j]*t
                if any(weighted[i] not in S[i] for i in ri):
                    okay = False
                    break
            if not okay:
                continue
            assert total_mass <= K
            assert total_rank_bits <= len(R)*len(C)+comb(pool_sizes+K,K).bit_length()
            if stats is not None:
                stats['accepted_joins'] += 1
            p = Counter({sum(g(x,mode) for x in H.values()):1})
            for key,local in joined:
                p = convolve(p,local)
            for h,count in p.items():
                assert h <= K
                ans[h] += count*factor
    return ans


def finite_diff(A,b,S,bounds,mode='mass'):
    """Literal finite-difference fallback; tiny instances only."""
    active,ranges,factor = normalize(A,b,S,bounds)
    if not factor:
        return Counter()
    ans=Counter()
    for d in product(*[sorted(s) for s in S]):
        D=sum(d)
        accum=Counter()
        for v in product(*(range(t+1) for t in d)):
            weight=((-1)**sum(t-y for t,y in zip(d,v)))*prod(comb(t,y) for t,y in zip(d,v))
            p=Counter({(0,0):1})
            for j in active:
                q=Counter()
                w=sum(A[i][j] for i in range(len(A)))
                for t in ranges[j]:
                    if w*t>D:
                        continue
                    z=prod(y**(A[i][j]*t) for i,y in enumerate(v))
                    if z:
                        q[(w*t,g(t,mode))]+=z
                nxt=Counter()
                for (i,h),a in p.items():
                    for (k,jj),z in q.items():
                        if i+k<=D:
                            nxt[(i+k,h+jj)]+=a*z
                p=nxt
            for (i,h),z in p.items():
                if i==D:
                    accum[h]+=weight*z
        denominator=prod(factorial(t) for t in d)
        for h,z in accum.items():
            assert z%denominator==0 and z//denominator>=0
            ans[h]+=factor*(z//denominator)
    return +ans


def comp_tests():
    checked=0
    for m in range(7):
        for a in range(7):
            N=ncomp(m,a)
            v=[unrank_comp(m,a,k) for k in range(N)]
            assert v==sorted(set(v))
            assert all(len(w)==m and sum(w)==a and rank_comp(w)==k for k,w in enumerate(v))
            if N:
                for bad in range(N, 1<<(N-1).bit_length()):
                    try:
                        unrank_comp(m,a,bad)
                    except ValueError:
                        pass
                    else:
                        raise AssertionError('padding accepted')
            checked+=N
    return checked


def run():
    stats=Counter()
    rng=random.Random(20261202)
    print('Composition rank/unrank vectors:',comp_tests())
    cases=[]
    # All active columns supported only on heavy rows; local collisions.
    cases.append(([[1,1,1]], [4], [{2,3,4}], [(0,2),(0,2),(0,2)], 2))
    # A heavy column with large support, and zero columns with finite factor.
    cases.append(([[1,1,0],[1,0,0],[1,1,0]], [2,2,2], [{1,2},{1,2},{1,2}], [(1,None),(0,2),(1,3)], 2))
    # Large multiplicity on a one-position column; mixed row restrictions.
    cases.append(([[2,0,0],[0,1,1]], [6,8], [{4,6},{7,8}], [(0,None),(0,None),(1,3)], 2))
    cases.append(([[0,0],[0,0]], [0,2], [{0},{0,2}], [(1,3),(0,2)], 1))
    cases.append(([[1,1],[0,1]], [0,1], [{0},{1}], [(0,None),(0,None)], 1))
    cases.append(([[1]], [1], [{1}], [(2,None)], 1))
    cases.append(([[1]], [3], [{0}], [(0,0)], 2))
    cases.append(([[1,1,0,0],[0,0,1,1]], [2,2], [{1,2},{1}], [(0,2)]*4, 2))
    for _ in range(240):
        r,c=rng.randint(1,5),rng.randint(1,5)
        A=[[rng.choice([0,0,1,1,2,3]) for j in range(c)] for i in range(r)]
        b=[rng.randrange(5) for i in range(r)]
        S=[{t for t in range(x+1) if rng.randrange(4)!=0} for x in b]
        bounds=[]
        for j in range(c):
            lo=rng.choice([0,0,0,1]); hi=rng.randint(lo,3)
            if any(A[i][j] for i in range(r)) and rng.randrange(4)==0:
                hi=None
            bounds.append((lo,hi))
        cases.append((A,b,S,bounds,rng.randint(1,4)))
    tests=0
    for A,b,S,bounds,B in cases:
        for mode in ['mass','support','count']:
            expect=raw_direct(A,b,S,bounds,mode)
            assert direct(A,b,S,bounds,mode)==expect
            actual=compressed(A,b,S,bounds,B,mode,stats)
            assert actual==expect,(A,b,S,bounds,B,mode,expect,actual)
            tests+=1
    print('Compressed profiles compared against independent brute force:',tests)
    print('Coverage counters:',dict(sorted(stats.items())))
    assert all(stats[k]>0 for k in ['heavy_row_cases','heavy_col_cases','multi_block_cases','local_collisions','accepted_joins'])
    df=0
    for A,b,S,bounds,B in cases:
        if sum(b)<=7 and df<60:
            for mode in ['mass','support']:
                assert finite_diff(A,b,S,bounds,mode)==raw_direct(A,b,S,bounds,mode),(A,b,S,bounds,mode)
                df+=1
    print('Finite-difference profiles compared against independent brute force:',df)
    # Explicit packing and contingency table examples.
    # Hyperedges {0,1,2}, {0}, {1}, {2}, {1,2}.
    A=[[1,1,0,0,0],[1,0,1,0,1],[1,0,0,1,1]]
    assert compressed(A,[1]*3,[{1}]*3,[(0,1)]*5,1,'support')==Counter({1:1,2:1,3:1})
    # 2x2 nonnegative table with all margins equal 2: exactly three tables.
    A=[[1,1,0,0],[0,0,1,1],[1,0,1,0],[0,1,0,1]]
    assert compressed(A,[2]*4,[{2}]*4,[(0,None)]*4,2,'mass')==Counter({4:3})
    print('Hypergraph exact cover example: 3, one of each size 1, 2, 3.')
    print('2x2 contingency table with margins (2,2): 3 tables.')
    print('PASS: all finite checks. No claim of implementing the fast oracle.')

if __name__=='__main__':
    run()
