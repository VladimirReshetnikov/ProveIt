#!/usr/bin/env python3
"""Exact finite tests of the reductions in main.tex (standard library only).
The clique backend deliberately enumerates labels: it is NOT the upstream fast
algorithm. The asymptotic result is a mathematical transfer of that algorithm.
"""
from itertools import product, permutations
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial, prod
from random import Random
from collections import Counter


def bits(n):
    return product((0, 1), repeat=n)


def table(legs, fn):
    return tuple(legs), {x: fn(*x) for x in bits(len(legs))}


def graph_edges(ts):
    c = Counter(e for ls, _ in ts for e in ls)
    assert all(v == 2 for v in c.values())
    return sorted(c)


def cycle_rank(ts):
    owners = {}
    parent = list(range(len(ts)))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for i, (ls, _) in enumerate(ts):
        assert len(set(ls)) == len(ls)
        for e in ls:
            if e in owners:
                parent[root(i)] = root(owners[e])
            else:
                owners[e] = i
    return len(graph_edges(ts)) - len(ts) + len({root(i) for i in range(len(ts))})


def brute_contract(ts):
    es = graph_edges(ts)
    z = 0
    for xs in bits(len(es)):
        assignment = dict(zip(es, xs))
        z += prod(t[tuple(assignment[e] for e in ls)] for ls, t in ts)
    return z


def join(t1, t2):
    a, f = t1
    b, g = t2
    shared = tuple(e for e in a if e in b)
    assert shared
    out = tuple(e for e in a+b if e not in shared)
    def entry(*x):
        val = dict(zip(out, x))
        ans = 0
        for s in bits(len(shared)):
            val.update(zip(shared, s))
            ans += f[tuple(val[e] for e in a)] * g[tuple(val[e] for e in b)]
        return ans
    return table(out, entry)


def kernel(ts):
    ts = list(ts)
    scalar = 1
    beta = cycle_rank(ts)
    while True:
        low = next((i for i, (ls, _) in enumerate(ts) if len(ls) <= 2), None)
        if low is None:
            break
        ls, f = ts[low]
        if not ls:
            scalar *= f[()]
            ts.pop(low)
            continue
        j = next(j for j, (legs, _) in enumerate(ts) if j != low and ls[0] in legs)
        merged = join(ts[low], ts[j])
        assert len(merged[0]) <= 3
        ts = [t for i,t in enumerate(ts) if i not in (low, j)] + [merged]
    assert all(len(ls) == 3 for ls, _ in ts)
    assert cycle_rank(ts) <= beta
    assert len(ts) <= 2*beta
    return scalar, ts


def matching_network(n, edges, monomer):
    # Each edge is (i,j,weight), i<j; only nonzero edges supplied.
    incident = [[] for _ in range(n)]
    for e, (i, j, w) in enumerate(edges):
        incident[i].append((e, w))
        incident[j].append((e, 1))
    next_edge = len(edges)
    ts = []
    for i in range(n):
        d = len(incident[i])
        if not d:
            ts.append(table((), lambda: monomer[i]))
            continue
        state = list(range(next_edge, next_edge+d+1))
        next_edge += d+1
        ts.append(table((state[0],), lambda x: int(x == 0)))
        for j, (e, w) in enumerate(incident[i]):
            ts.append(table((state[j], e, state[j+1]),
                       lambda a,x,b,w=w: (w if x else 1) if b == a+x else 0))
        ts.append(table((state[-1],), lambda x,i=i: 1 if x else monomer[i]))
    return ts


def grouped_contract(ts, groups, k, modulus=None):
    """Explicit construction of padded clique tables, followed by brute force.
    The groups are a supplied small test grouping, not the asymptotic selector.
    """
    assert len(ts) == len(groups)
    owner = {}
    for i, (ls, _) in enumerate(ts):
        for e in ls:
            owner.setdefault(e, []).append(i)
    assert all(len(x)==2 for x in owner.values())
    internal = [[] for _ in range(k)]
    cross = {(a,b): [] for a in range(k) for b in range(a+1,k)}
    for e, (i,j) in sorted(owner.items()):
        a,b = sorted((groups[i],groups[j]))
        if a == b: internal[a].append(e)
        else: cross[a,b].append(e)
    lam = max([1]+[len(es) for es in cross.values()])
    next_id = max(owner, default=-1)+1
    padded = {}
    dummy = set()
    for ab, es in cross.items():
        new = list(range(next_id,next_id+lam-len(es)))
        next_id += len(new)
        dummy.update(new)
        padded[ab] = es+new
    clique = []
    for a in range(k):
        external = tuple(e for ab, es in padded.items() if a in ab for e in es)
        local = [ts[i] for i in range(len(ts)) if groups[i] == a]
        def evaluate(*xs):
            assign = dict(zip(external,xs))
            if any(assign[e] for e in external if e in dummy): return 0
            s = 0
            for ys in bits(len(internal[a])):
                assign.update(zip(internal[a],ys))
                s += prod(f[tuple(assign[e] for e in ls)] for ls,f in local)
            return s if modulus is None else s % modulus
        clique.append(table(external, evaluate))
    val = brute_contract(clique)
    return val if modulus is None else val % modulus


def monomer_sum(n, edges, monomer):
    scalar, ts = kernel(matching_network(n, edges, monomer))
    return scalar*brute_contract(ts)


def direct_matching(n, edges, monomer):
    # Independent recurrence on vertex subsets, with signed weights.
    adj = [[0]*n for _ in range(n)]
    for i,j,w in edges: adj[i][j] = adj[j][i] = w
    @lru_cache(None)
    def rec(mask):
        if mask == 0: return 1
        i = (mask & -mask).bit_length()-1
        rest = mask ^ (1<<i)
        return monomer[i]*rec(rest)+sum(adj[i][j]*rec(rest^(1<<j))
            for j in range(n) if rest>>j&1 and adj[i][j])
    return rec((1<<n)-1)


def simplex(n,r):
    if r == 0:
        yield ()
    else:
        for i in range(n+1):
            for tail in simplex(n-i,r-1):
                yield (i,)+tail


def subindices(a):
    return product(*(range(x+1) for x in a))


def falling(a):
    p = [1]
    for j in range(a):
        q = [0]*(len(p)+1)
        for i,c in enumerate(p):
            q[i] -= j*c
            q[i+1] += c
        p = q
    return p


def wick_from_values(values,C):
    r = len(C)
    moments = { (0,)*r: 1 }
    indices = sorted(values,key=lambda a:(sum(a),a))
    for a in indices:
        if not sum(a): continue
        i = next(i for i,x in enumerate(a) if x)
        total = 0
        for j in range(r):
            choices = a[j] - (i==j)
            if choices > 0:
                b = list(a); b[i] -= 1; b[j] -= 1
                total += choices*C[i][j]*moments[tuple(b)]
        moments[a] = total
    answer = Fraction(0)
    for a in indices:
        ca = sum((-1)**(sum(a)-sum(b))*prod(comb(x,y) for x,y in zip(a,b))*values[b]
                 for b in subindices(a))
        polys = [falling(x) for x in a]
        wb = sum(prod(p[j] for p,j in zip(polys,b))*moments[b]
                 for b in subindices(a))
        answer += ca*Fraction(wb,prod(factorial(x) for x in a))
    return answer


def mixed_haf(S,U,C):
    n,r = len(S),len(C)
    dS = prod(Fraction(x).denominator for row in S for x in row)
    dU = prod(Fraction(x).denominator for row in U for x in row)
    dC = prod(Fraction(x).denominator for row in C for x in row)
    q = dS*dU*dU*dC
    S = [[int(Fraction(x)*q) for x in row] for row in S]
    U = [[int(Fraction(x)*dU) for x in row] for row in U]
    C = [[int(Fraction(x)*dS*dC) for x in row] for row in C]
    edges = [(i,j,S[i][j]) for i in range(n) for j in range(i+1,n) if S[i][j]]
    values = {}
    for y in simplex(n,r):
        monomer = [sum(x*z for x,z in zip(row,y)) for row in U]
        values[y] = monomer_sum(n,edges,monomer)
    v = wick_from_values(values,C)
    assert v.denominator == 1
    return v/Fraction(q**(n//2))


def full_matrix(S,U,C):
    n,r = len(S),len(C)
    return [[S[i][j]+sum(U[i][a]*C[a][b]*U[j][b] for a in range(r) for b in range(r))
             for j in range(n)] for i in range(n)]


def direct_haf(A):
    n = len(A)
    return direct_matching(n,[(i,j,A[i][j]) for i in range(n) for j in range(i+1,n) if A[i][j]],[0]*n)


def perm(A):
    return sum(prod(A[i][j] for i,j in enumerate(p)) for p in permutations(range(len(A))))


def mixed_per(S,U,V):
    n,r = len(S),len(U[0]) if S else 0
    H = [[0]*(2*n) for _ in range(2*n)]
    for i in range(n):
        for j in range(n): H[i][n+j] = H[n+j][i] = S[i][j]
    W = [row+[0]*r for row in U] + [[0]*r+row for row in V]
    C = [[int((a+r)%(2*r)==b) for b in range(2*r)] for a in range(2*r)]
    return mixed_haf(H,W,C)


def main():
    rng=Random(20261201)
    nc=0
    for n in range(1,9):
        for _ in range(12):
            es=[(i,j,rng.choice([-2,-1,1,2])) for i in range(n) for j in range(i+1,n) if rng.random()<.22]
            a=[rng.randrange(-3,4) for _ in range(n)]
            assert monomer_sum(n,es,a)==direct_matching(n,es,a)
            nc+=1
    print(f"PASS: {nc} signed monomer-dimer/kernel cases")
    # Small cubic networks: triple parallel edges, K4, and empty groups.
    ts=[table((0,1,2),lambda *x:rng.randrange(-4,5)),table((0,1,2),lambda *x:rng.randrange(-4,5))]
    assert grouped_contract(ts,[0,1],3)==brute_contract(ts)
    assert grouped_contract(ts,[0,1],3,7)==brute_contract(ts)%7
    es=[(i,j) for i in range(4) for j in range(i+1,4)]
    ts=[table(tuple(e for e,ij in enumerate(es) if i in ij),lambda *x:rng.randrange(-4,5)) for i in range(4)]
    for gs,k in [([0,0,1,1],2),([0,1,2,2],3),([0,0,0,0],2)]:
        assert grouped_contract(ts,gs,k)==brute_contract(ts)
        assert grouped_contract(ts,gs,k,11)==brute_contract(ts)%11
    print("PASS: 8 clique padding/grouping/modular checks (including parallel edges and empty groups)")
    hc=0
    for n in (0,2,4,6,8):
        for r in range(3):
            for _ in range(5):
                S=[[0]*n for _ in range(n)]
                for i in range(n):
                    for j in range(i+1,n):
                        if rng.random()<.28: S[i][j]=S[j][i]=Fraction(rng.randrange(-3,4),rng.randrange(1,4))
                U=[[Fraction(rng.randrange(-2,3),rng.randrange(1,4)) for _ in range(r)] for _ in range(n)]
                C=[[0]*r for _ in range(r)]
                for i in range(r):
                    for j in range(i,r): C[i][j]=C[j][i]=Fraction(rng.randrange(-2,3),rng.randrange(1,4))
                assert mixed_haf(S,U,C)==direct_haf(full_matrix(S,U,C))
                hc+=1
    print(f"PASS: {hc} mixed signed rational hafnians, including rank zero and empty matrices")
    pc=0
    for n in (1,2,3,4):
        for r in (0,1,2):
            for _ in range(3):
                S=[[Fraction(rng.randrange(-2,3),rng.randrange(1,4)) if rng.random()<.35 else 0 for j in range(n)] for i in range(n)]
                U=[[rng.randrange(-2,3) for _ in range(r)] for i in range(n)]
                V=[[Fraction(rng.randrange(-2,3),rng.randrange(1,4)) for _ in range(r)] for i in range(n)]
                A=[[S[i][j]+sum(U[i][a]*V[j][a] for a in range(r)) for j in range(n)] for i in range(n)]
                assert mixed_per(S,U,V)==perm(A)
                pc+=1
    print(f"PASS: {pc} mixed signed rational permanents against permutation enumeration")
    print("Finite checks only; no test or implementation of the imported fast clique algorithm.")

if __name__ == '__main__':
    main()
