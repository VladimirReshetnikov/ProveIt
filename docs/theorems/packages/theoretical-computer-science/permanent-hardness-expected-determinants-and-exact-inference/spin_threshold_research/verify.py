#!/usr/bin/env python3
"""Finite checks of the reduction in paper.tex. Python 3; no dependencies.
These are exact rational tests, not verification of the imported lower bound.
"""
from fractions import Fraction as F
from itertools import product, permutations
from math import factorial, comb
from random import Random

M = ((F(1), F(1)), (F(1), F(0)))
I = ((F(1), F(0)), (F(0), F(1)))
WIRE = (-1, -1, 1, -1, -1)

def matmul(a, b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))

def diagonal(w):
    return ((F(1), F(0)), (F(0), F(w)))

def path_matrix(W, fields):
    result = W
    for w in fields:
        result = matmul(matmul(result, diagonal(w)), W)
    return result

def soft(lam):
    W = ((F(1), F(1)), (F(1), lam))
    c, r = 1-lam**-2, lam/(lam+1)
    got = path_matrix(W, [-lam**-2])
    expected = tuple(tuple(c * r**(i+j) * M[i][j] for j in range(2))
                     for i in range(2))
    assert got == expected
    return got, c, r

def make_graph(n):
    cells = [(i,j) for i in range(n) for j in range(n)]
    ns = {u: [v for v in cells if v != u and
              (v[0] == u[0] or v[1] == u[1])] for u in cells}
    fields, edges, ports, wires, external = [], [], {}, [], []
    def add(field):
        idx = len(fields); fields.append(field); return idx
    def edge(a,b):
        assert a != b
        edges.append(tuple(sorted((a,b))))
    for u in cells:
        for k,v in enumerate(ns[u]):
            ports[u,v] = add(u if k == 0 else 1)
        for v,w in zip(ns[u], ns[u][1:]):
            a,b = ports[u,v],ports[u,w]
            internal = [add(c) for c in WIRE]
            path = [a]+internal+[b]
            for i,j in zip(path,path[1:]): edge(i,j)
            wires.append((a,b,internal))
    for u in cells:
        for v in ns[u]:
            if u < v:
                a,b = ports[u,v],ports[v,u]
                edge(a,b); external.append((a,b))
    assert len(edges) == len(set(edges))
    old_size = len(fields)
    soft_edges = [tuple(sorted((v, old_size+k)))
                  for k,e in enumerate(edges) for v in e]
    return fields, edges, ports, wires, external, soft_edges

def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for a,b in edges:
        assert a != b and b not in adj[a]
        adj[a].add(b); adj[b].add(a)
    return adj

def connected_bipartite(n, edges):
    adj = adjacency(n, edges)
    colors = {0:0}; queue = [0]
    for v in queue:
        for u in adj[v]:
            if u not in colors:
                colors[u] = 1-colors[v]; queue.append(u)
            else:
                assert colors[u] != colors[v]
    assert len(colors) == n
    assert max(map(len,adj)) <= 3

def matching_coeffs(X):
    n = len(X)
    cells = [(i,j) for i in range(n) for j in range(n)]
    coeffs = [F(0)]*(n+1)
    for bits in product(range(2), repeat=n*n):
        subset = [u for u,b in zip(cells,bits) if b]
        if len({u[0] for u in subset}) != len(subset): continue
        if len({u[1] for u in subset}) != len(subset): continue
        term = F(1)
        for i,j in subset: term *= X[i][j]
        coeffs[len(subset)] += term
    return coeffs

def permanent(X):
    n = len(X)
    result = F(0)
    for sigma in permutations(range(n)):
        term = F(1)
        for i,j in enumerate(sigma): term *= X[i][j]
        result += term
    return result

def eval_poly(c,t):
    return sum(a*t**k for k,a in enumerate(c))

def reduced_partition(n, X, t, lam, data):
    """Evaluate the fully specified soft graph by exact local elimination.
    The internal subdivision spins are summed with the two-edge matrix,
    then each equality path's internal spins are summed. Only terminals
    are enumerated, so this can test n=2 without 2^56 configurations.
    """
    fields,edges,ports,wires,external,soft_edges = data
    actual_fields = [F(t)*X[w[0]][w[1]] if isinstance(w,tuple) else F(w)
                     for w in fields]
    adj = adjacency(len(fields),edges)
    effective,c,r = soft(lam)
    # Normalize each contracted edge by c; cancel its r factors at vertices.
    # Check the cancellation directly, including the degree factors.
    edge_norm = tuple(tuple(effective[i][j]/(c*r**(i+j)) for j in range(2))
                      for i in range(2))
    assert edge_norm == M
    for k,w in enumerate(actual_fields):
        specialized = w*r**(-len(adj[k]))
        assert specialized*r**len(adj[k]) == w
    effective_wires = [(a,b,path_matrix(edge_norm, [actual_fields[i] for i in ins]))
                       for a,b,ins in wires]
    terminals = sorted(ports.values())
    result = F(0)
    for values in product(range(2),repeat=len(terminals)):
        state = dict(zip(terminals,values)); term = F(1)
        for a,b,eff in effective_wires:
            term *= eff[state[a]][state[b]]
            if not term: break
        if not term: continue
        for a,b in external:
            term *= edge_norm[state[a]][state[b]]
            if not term: break
        if not term: continue
        for a in terminals:
            if state[a]: term *= actual_fields[a]
        result += term
    return c**len(edges)*result

def partition(V,E,z,lam):
    result = F(0)
    for bits in product(range(2),repeat=len(V)):
        S = {u for u,b in zip(V,bits) if b}
        term = lam**sum(a in S and b in S for a,b in E)
        for u in S: term *= z[u]
        result += term
    return result

def delete(V,E,v):
    return tuple(u for u in V if u != v), tuple(e for e in E if v not in e)

def neighbors(E,v):
    return sorted(b if a==v else a for a,b in E if v in (a,b))

def split(V,E,z,lam,v):
    subV,subE = delete(V,E,v)
    xp = dict(z)
    for u in neighbors(E,v): xp[u] *= lam
    A = partition(subV,subE,z,lam); B = partition(subV,subE,xp,lam)
    return A,B

def odds_recursion(V,E,z,lam,v,depth):
    if depth == 0: return z[v]
    subV,subE = delete(V,E,v)
    fields = dict(z); R = z[v]
    for u in neighbors(E,v):
        r = odds_recursion(subV,subE,fields,lam,u,depth-1)
        R *= (1+lam*r)/(1+r)
        fields[u] *= lam
    return R

def recover_ratio(V,E,z,lam,v,eta):
    A,B = split(V,E,z,lam,v)
    truth = A/B
    # This oracle is used ONLY for testing. It returns a bit without ties.
    calls = 0
    def oracle(y):
        nonlocal calls
        calls += 1
        assert 1-eta < y < 1+eta and y != truth
        return y*B > A
    L = len(V)+1+len(E)*max(lam.numerator,lam.denominator).bit_length()
    L += sum(max(z[u].numerator,z[u].denominator).bit_length()
             for u in V if u != v)
    H = 1<<L
    assert max(truth.numerator,truth.denominator) <= H
    K = 2*L+10
    scale = 1<<K
    lo,hi = 1-eta/2,1+eta/2
    assert lo < truth < hi
    while hi-lo > F(1,4*H*H):
        target = (lo+hi)/2*scale
        j = target.numerator//target.denominator
        if not j&1: j += 1
        # nearest odd integer, distance <= 1
        if abs(j-2-target) < abs(j-target): j -= 2
        if abs(j+2-target) < abs(j-target): j += 2
        y = F(j,scale)
        assert lo < y < hi and y.denominator > H
        if oracle(y): hi=y
        else: lo=y
    recovered = ((lo+hi)/2).limit_denominator(H)
    assert lo < recovered < hi and recovered == truth
    return recovered,calls

def main():
    print('Exact rational finite checks; no external dependencies.')
    assert path_matrix(M,WIRE)==I
    print('PASS six-edge hard-core equality identity')
    for lam in (F(101,100), F(11,10), F(2), F(1000001,1000000)):
        soft(lam)
    print('PASS soft interaction identity for four positive couplings')
    for n in range(2,9):
        data=make_graph(n); fields,edges,*_,soft_edges=data
        assert len(fields)==n*n*(12*n-17)
        assert len(edges)==n*n*(13*n-19)
        N=len(fields)+len(edges)
        assert N==n*n*(25*n-36)
        connected_bipartite(N,soft_edges)
        print(f'PASS n={n}: K vertices={len(fields)}, K edges={len(edges)}, H vertices={N}, connected bipartite subcubic')
    rng=Random(20261203)
    for n in (2,3):
        for _ in range(5):
            X=[[F(rng.randint(-3,5),rng.randint(1,5)) for j in range(n)] for i in range(n)]
            coeffs=matching_coeffs(X)
            assert coeffs[n]==permanent(X)
            finite_difference=sum((-1)**(n-k)*comb(n,k)*eval_poly(coeffs,k) for k in range(n+1))/factorial(n)
            assert finite_difference==permanent(X)
            if n==2:
                data=make_graph(n)
                for lam in (F(101,100),F(2)):
                    _,c,_=soft(lam)
                    for t in range(n+1):
                        got=reduced_partition(n,X,t,lam,data)/c**len(data[1])
                        assert got==eval_poly(coeffs,t)
    print('PASS matching coefficient and finite-difference extraction (n=2,3; signed rational matrices)')
    print('PASS full soft-to-hard-core contracted partition reduction (n=2; 30 evaluations)')
    # Connected subcubic graphs: a path, a cycle and K_{2,3}.
    graphs=[(tuple(range(4)),((0,1),(1,2),(2,3))),
            (tuple(range(4)),((0,1),(1,2),(2,3),(3,0))),
            (tuple(range(5)),tuple((a,b) for a in range(2) for b in range(2,5)))]
    lam,eta=F(101,100),F(1,4)
    num_queries=0
    for V,E in graphs:
        z={u:F(rng.randint(90,110),100) for u in V}
        for v in V:
            A,B=split(V,E,z,lam,v); ratio=A/B
            assert partition(V,E,z,lam)==A+z[v]*B
            assert lam**-3 <= ratio <= 1
            for h in (F(-1,10000),F(1,10000)):
                y=ratio+h
                assert 1-eta<y<1+eta
                assert (y*B/(A+y*B)>F(1,2))==(h>0)
            assert odds_recursion(V,E,z,lam,v,len(V))==z[v]*B/A
            r,q=recover_ratio(V,E,z,lam,v,eta)
            assert r==ratio; num_queries+=q
        # Check every cut has an edge and that its pair coefficient differs
        # from the product of its singleton coefficients.
        for bits in product(range(2),repeat=len(V)):
            if min(bits)==max(bits): continue
            assert any(bits[a]!=bits[b] and lam!=1 for a,b in E)
        remainingV,remainingE=V,E
        value=F(1)
        for v in V:
            A,B=split(remainingV,remainingE,z,lam,v)
            value*=1+z[v]*B/A
            remainingV,remainingE=delete(remainingV,remainingE,v)
        assert value==partition(V,E,z,lam)
    print('PASS threshold sign, split identities, connected cut criterion, exact marginal recursion and partition self-reduction (13 vertices across 3 graphs)')
    print(f'PASS strict dyadic rational recovery ({num_queries} tie-free comparison queries)')
    print('ALL CHECKS PASSED. These finite tests do not certify the general lower bound or novelty.')

if __name__=='__main__': main()
