"""Finite independent regressions; uses exact integer/rational arithmetic.
Run: python3 verify.py. No dependencies beyond Python's standard library.
The dense affine hash enumeration is a correctness test of the estimator,
NOT the linear-size hash construction used by the asymptotic proof.
"""
from compiler import CNF, count, paths
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def graphs(n):
    es = list(combinations(range(n), 2))
    for mask in range(1 << len(es)):
        yield [e for i,e in enumerate(es) if mask >> i & 1]


def subsets(n):
    for mask in range(1 << n):
        yield {i for i in range(n) if mask >> i & 1}


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for u,v in edges:
        adj[u].add(v); adj[v].add(u)
    return adj


def distances(adj, S, v):
    dist = {v:0}
    queue = [v]
    for u in queue:
        for w in adj[u] & S:
            if w not in dist:
                dist[w] = dist[u]+1; queue.append(w)
    return dist


def components(adj, S):
    left = set(S)
    parts = []
    while left:
        part = set(distances(adj, S, min(left)))
        parts.append(part); left -= part
    return parts


def interpolation(values):
    return sum((-1)**i*comb(len(values), i+1)*a for i,a in enumerate(values))


def test_identities():
    checks = 0; gc = 0; ordered_counterexample = False
    for n in range(6):
        SS = list(subsets(n))
        for es in graphs(n):
            gc += 1
            adj = adjacency(n,es)
            alpha = max(len(S) for S in SS if all(not {u,v}<=S for u,v in es))
            cs = []
            pths = {d:list(paths(n, es, d)) for d in range(1,max(2,n))}
            for S in SS:
                parts = components(adj, S); c = len(parts); cs.append(c)
                assert c <= alpha
                for q in (1,2,3,4):
                    # Enumerate consistent colors independently of component count.
                    actual = sum(1 for col in product(range(q),repeat=len(S))
                                 if (not S or col[0]==0)
                                 and all(dict(zip(sorted(S),col))[u]==dict(zip(sorted(S),col))[v]
                                         for u,v in es if {u,v}<=S)) if S else 0
                    assert actual == (q**(c-1) if c else 0)
                    if q==2: assert actual%2 == (c==1)
                    for b in (0,1):
                        signed = actual if b else 1-actual
                        if q==2: assert signed%2 == (b==(c==1))
                    checks += 1
                for d, pp in pths.items():
                    elig = {v for v in S if v!=min(S) and not any(
                        P[0]==v and P[-1]<v and set(P)<=S for P in pp)}
                    # Verify by independent shortest path computation.
                    expect = {v for v in S if v!=min(S) and not any(
                        u<v and h<=d for u,h in distances(adj,S,v).items())}
                    assert elig==expect
                    value = sum((-1)**len(M) for M in subsets(len(elig))) if S else 0
                    assert value == int(bool(S) and not elig)
                    if c!=1: assert value==0
                    if c==1 and max(max(distances(adj,S,v).values()) for v in S)<=d:
                        assert value==1
                    if c==1 and value==0: ordered_counterexample=True
                    checks += 1
            D = max(0,alpha-1)
            vals = [sum(q**(c-1) for c in cs if c) for q in range(1,D+2)]
            assert interpolation(vals)==sum(c==1 for c in cs)
            checks += 1
    assert ordered_counterexample
    print(f'PASS: component, marker, and interpolation identities; {gc} graphs, {checks} checks')


def test_compiler():
    tests = 0
    for n in range(4):
        for es in graphs(n):
            adj = adjacency(n, es)
            for signed,q,d in [(False,2,None),(True,1,None),(True,2,None),(True,3,None),(True,2,max(1,n-1))]:
                cnf = CNF(); x = [cnf.var() for _ in range(n)]
                # Negative labels on alternating vertices.
                labels = [v if i%2==0 else -v for i,v in enumerate(x)]
                out = cnf.graph_gate(labels,es,signed=signed,q=q,d=d)
                assert max(map(len,cnf.clauses),default=0)<=max(4, (d or 0)+2)
                if signed:
                    N, plus, minus = cnf.signed_formulas()
                else: N, plus = cnf.n, cnf.clauses
                for S in subsets(n):
                    selected = {i for i in range(n) if (i in S)==(i%2==0)}
                    c = len(components(adj,selected))
                    a = int(c==1) if d is not None else (q**(c-1) if c else 0)
                    pins = [v if i in S else -v for i,v in enumerate(x)]
                    for b in (0,1):
                        pp = pins + [out if b else -out]
                        v = count(N,plus,pp)
                        if signed:
                            v -= count(N,minus,pp)
                            assert v==(a if b else 1-a)
                        else:
                            assert v%2 == (b==(c==1))
                        tests+=1
    # Composition with nested graph gates, negation, and an input CNF predicate.
    # x=(x0,x1,x2); c= x0 OR NOT x2; a=Conn(path on (x0, NOT x1, c));
    # b=Conn(edge on (a, x2)); accept when a != b and c.
    es = [(0,1),(1,2)]
    direct = 0
    for bits in product((0,1),repeat=3):
        x0,x1,x2=bits; c=x0 or not x2
        a=len(components(adjacency(3,es),{i for i,z in enumerate([x0,not x1,c]) if z}))==1
        b=a or bool(x2) # on a single edge every nonempty selection is connected
        direct+=bool(c and (a!=b))
    vals=[]
    for signed,q,d in [(False,2,None),(True,1,None),(True,2,None),(True,2,2)]:
        cnf=CNF(); x0,x1,x2=[cnf.var() for _ in range(3)]
        c=cnf.cnf_gate([[x0,-x2]],signed=signed)
        a=cnf.graph_gate([x0,-x1,c],es,signed=signed,q=q,d=d)
        b=cnf.graph_gate([a,x2],[(0,1)],signed=signed,q=q,d=d)
        out=cnf.gate([a,b,c],lambda a,b,c:(a^b)&c); cnf.add(out)
        if signed:
            N,P,M=cnf.signed_formulas(); v=count(N,P)-count(N,M)
            if d is None: vals.append(v)
            else: assert v==direct
        else: assert count(cnf.n,cnf.clauses)%2==direct%2
        tests+=1
    assert interpolation(vals)==direct
    print(f'PASS: explicit CNF compiler (including nested and negated gates); {tests} fixed-input/output or composed checks')


def test_hash():
    checks=0
    # All solution families of up to 3 input bits; exact expectation by
    # enumerating all dense affine maps for k=0,1,2 (rows are independent).
    for n in range(1,4):
        for k in range(3):
            rows=list(product(range(1<<n),range(2)))
            buckets=[]
            for H in product(rows,repeat=k):
                mask=sum(1<<x for x in range(1<<n) if all(
                    ((a&x).bit_count()&1)==b for a,b in H))
                buckets.append(mask)
            for fam in range(1<<(1<<n)):
                C=fam.bit_count(); mu=F(C,1<<k)
                X=[(fam & h).bit_count() for h in buckets]
                p=F(sum(v%2 for v in X),len(X))
                assert F(sum(X),len(X))==mu
                assert F(sum(v*(v-1) for v in X),len(X))==F(C*(C-1),1<<(2*k))
                assert 0<=mu-p<=mu*mu
                checks+=1
    # Worst-case scale selection with only interval knowledge of p_k:
    # k0 necessarily qualifies; for each possible selected k>=k0, every
    # qualifying estimate within the error envelope satisfies relative error.
    scales=0
    for n in range(1,10):
        for C in range(1,(1<<n)+1):
            for eps in [F(1),F(1,2),F(1,3),F(1,10),F(1,37)]:
                if eps<=F(1,1<<n): continue
                t=eps/8; eta=eps*t/64
                K=n; y=F(1)
                while y>t: y/=2;K+=1
                k0=0
                while F(C,1<<k0)>t:k0+=1
                assert k0<=K
                mu=F(C,1<<k0)
                assert mu-mu*mu-eta>t/4
                for k in range(k0,K+1):
                    mu=F(C,1<<k)
                    lo=max(t/4,mu-mu*mu-eta,0); hi=min(mu+eta,1)
                    if lo<=hi:
                        assert max(abs(lo-mu),abs(hi-mu))<=eps*mu
                        scales+=1
    print(f'PASS: odd-bucket moments ({checks} cases); robust scale selection ({scales} intervals)')


def test_reliability():
    tests=0
    for C in range(21):
        for D in range(21):
            if not C+D: continue
            for eps in [F(1),F(1,2),F(1,10)]:
                theta=eps/4
                for s,t in product([-1,1],repeat=2):
                    A=C*(1+s*theta);B=D*(1+t*theta)
                    r=A/(A+B);c=F(C,C+D)
                    assert abs(r-c)<=eps*c and abs(r-c)<=eps*(1-c)
                    tests+=1
    print(f'PASS: relative normalization of both tails ({tests} cases)')

if __name__=='__main__':
    test_identities();test_compiler();test_hash();test_reliability()
    print('All finite regression checks passed.')
