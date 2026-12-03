#!/usr/bin/env python3
"""Exact finite checks of all monomials, including colored coordinate restrictions.
No fast matrix multiply or spectral-rank oracle is implemented."""
from collections import defaultdict, Counter
from itertools import combinations
from random import Random
from fractions import Fraction
from predict import structure


def check(weights,edges):
    n=len(weights); st=structure(weights,edges); chains=st['chains']; heavy=st['heavy']
    # Path label (initial vertex, tuple of arrow IDs); distinct parallel arrows remain distinct.
    outgoing=[[] for _ in weights]
    for e,(u,v) in enumerate(edges): outgoing[u].append(e)
    def paths(v):
        yield (v,())
        for e in outgoing[v]:
            for _,tail in paths(edges[e][1]): yield (v,(e,)+tail)
    ps=[p for v in range(n) for p in paths(v)]
    def end(p): return edges[p[1][-1]][1] if p[1] else p[0]
    def sub(p,lo,hi):
        return (p[0] if lo==0 else edges[p[1][lo-1]][1],p[1][lo:hi])
    P=[0]*n; S=[0]*n; D=0
    for p in ps:
        P[end(p)]+=weights[p[0]]; S[p[0]]+=weights[end(p)]
        D+=weights[p[0]]*weights[end(p)]
    assert (P,S,D)==(st['P'],st['S'],st['D'])
    # Ground truth of the entire bilinear tensor, with all internal scalar indices.
    expected=set()
    for p in ps:
        potentials=[st['potential'][p[0]]]+[st['potential'][edges[e][1]] for e in p[1]]
        assert potentials==sorted(potentials)
        for e,a,b in zip(p[1],potentials,potentials[1:]):
            if a==b: assert e in heavy
        for j in range(len(p[1])+1):
            a=sub(p,0,j); b=sub(p,j,len(p[1])); v=end(a)
            for alpha in range(weights[p[0]]):
                for gamma in range(weights[v]):
                    for beta in range(weights[end(p)]):
                        term=((a,alpha,gamma),(b,gamma,beta),(p,alpha,beta))
                        assert term not in expected
                        expected.add(term)
    def entries(v): return [p for p in ps if end(p)==v and (not p[1] or p[1][-1] not in heavy)]
    def exits(v): return [p for p in ps if p[0]==v and (not p[1] or p[1][0] not in heavy)]
    E=[[ (p,a) for p in entries(v) for a in range(weights[p[0]])] for v in range(n)]
    F=[[ (p,b) for p in exits(v) for b in range(weights[end(p)])] for v in range(n)]
    def realize(record):
        cid,*_=record['id']; vs,es=chains[cid]; I,J,K=record['I'],record['J'],record['K']
        rows=[(i,p,a) for i in range(*I) for p,a in E[vs[i]]]
        cols=[(k,p,b) for k in range(*K) for p,b in F[vs[k]]]
        mids=[(j,g) for j in J for g in range(weights[vs[j]])]
        assert (len(rows),len(mids),len(cols))==record['shape']
        X=set();Y=set();Z=set(); terms=set()
        for i,p,a in rows:
            for j,g in mids:
                assert i<=j
                x=((p[0],p[1]+tuple(es[i:j])),a,g)
                assert x not in X; X.add(x)
        for j,g in mids:
            for k,q,b in cols:
                assert j<=k
                y=((vs[j],tuple(es[j:k])+q[1]),g,b)
                assert y not in Y;Y.add(y)
        for i,p,a in rows:
            for k,q,b in cols:
                z=((p[0],p[1]+tuple(es[i:k])+q[1]),a,b)
                assert z not in Z; Z.add(z)
                for j,g in mids:
                    x=((p[0],p[1]+tuple(es[i:j])),a,g)
                    y=((vs[j],tuple(es[j:k])+q[1]),g,b)
                    term=(x,y,z)
                    assert term not in terms
                    terms.add(term)
        assert len(terms)==len(rows)*len(mids)*len(cols)
        assert max(len(X),len(Y),len(Z))<=D
        return X,Y,Z,terms
    # Verify the predecessor's unsplit block decomposition separately.
    seen=set()
    for record in st['blocks']:
        *_,terms=realize(record)
        assert seen.isdisjoint(terms); seen.update(terms)
    assert seen==expected
    # Verify the new split decomposition and direct sums, including unwanted cross terms.
    colors=defaultdict(lambda: [set(),set(),set(),set()]); seen=set()
    for record in st['split']:
        data=realize(record)
        assert seen.isdisjoint(data[3]);seen.update(data[3])
        target=colors[record['color']]
        for a,b in zip(target,data):
            assert a.isdisjoint(b); a.update(b)
    assert seen==expected
    # Test actual restriction by retaining ONLY first/second coordinates; no output projection necessary.
    for X,Y,Z,T in colors.values():
        got={term for term in expected if term[0] in X and term[1] in Y}
        assert got==T
        assert {term[2] for term in got}==Z
    L=D.bit_length(); assert len(colors)<=(2*L-1)*(L+1)**2
    return len(expected),len(colors),len(st['blocks']),len(st['split'])


def fans(M,h,N):
    edges=[(u,M) for u in range(M)]+[(M+i,M+i+1) for i in range(h-1)]+[(M+h-1,M+h+i) for i in range(N)]
    return [1]*(M+h+N),edges


def main():
    totals=[0,0,0,0]; cases=Counter()
    def run(label,w,e):
        a=check(w,e); cases[label]+=1
        for i,b in enumerate(a): totals[i]+=b
    # Every simple DAG on five vertices with edges in one fixed topological order.
    pairs=list(combinations(range(5),2))
    for mask in range(1<<len(pairs)):
        edges=[e for i,e in enumerate(pairs) if mask>>i&1]
        run('exhaustive scalar DAGs', [1]*5,edges)
    rng=Random(20261202)
    for _ in range(240):
        n=rng.randrange(1,8); perm=list(range(n)); rng.shuffle(perm)
        edges=[]
        for i,j in combinations(range(n),2):
            if rng.random()<.32:
                edges.extend([(perm[i],perm[j])]*rng.randrange(1,3))
        run('random weighted multiquivers',[rng.randrange(1,4) for _ in range(n)],edges)
    for h in range(1,8):
        run('weighted chains',[1+(i%3) for i in range(h)],[(i,i+1) for i in range(h-1)])
        for M,N in [(1,1),(2,3),(4,4)]:
            w,e=fans(M,h,N); run('connected fans',w,e)
            st=structure(w,e)
            assert st['D']==M+N+M*h+h*N+M*N+h*(h+1)//2
            assert st['H']==h+2
    for b,ans in [(Fraction(1),Fraction(9,8)),(Fraction(5,4),Fraction(169,160)),(Fraction(3,2),Fraction(49,48)),(Fraction(7,4),Fraction(225,224)),(Fraction(2),Fraction(1)),(Fraction(3),Fraction(1))]:
        assert 1+max(0,2-b)**2/(8*b)==ans
    for k,v in cases.items(): print(f'{k}: {v}')
    print(f'Total cases: {sum(cases.values())}')
    print(f'Ground-truth bilinear monomials checked: {totals[0]}')
    print(f'Exact color restrictions checked: {totals[1]}')
    print(f'Original block realizations checked: {totals[2]}')
    print(f'Split block realizations checked: {totals[3]}')
    print('Fan dimension/height identities and six exact rational exponent values: PASS')
    print('All finite checks passed. No asymptotic or external theorem verified by this code.')

if __name__=='__main__': main()
