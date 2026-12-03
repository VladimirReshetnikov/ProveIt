#!/usr/bin/env python3
"""Exact small-instance checks; no external packages. Not a proof of asymptotic bounds."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb
from random import Random


def grid(h, w):
    return h*w, [(i*w+j,i*w+j+1) for i in range(h) for j in range(w-1)] + [(i*w+j,(i+1)*w+j) for i in range(h-1) for j in range(w)]


def adj(n, edges):
    a=[set() for _ in range(n)]
    for i,j in edges: a[i].add(j);a[j].add(i)
    return a


def grid_extension(r):
    n, e = grid(r, r+1)
    return n+1, e+[(0,n)]


def incident(n, edges):
    return [[k for k,(u,v) in enumerate(edges) if i in (u,v)] for i in range(n)]


def owners(n, edges):
    # Use a square at the top left as the cycle; find it without assuming indexing.
    a=adj(n,edges)
    cyc=None
    for u in range(n):
        for v,w in combinations(sorted(a[u]),2):
            for z in sorted((a[v]&a[w])-{u}):
                cyc=[u,v,z,w]; break
            if cyc: break
        if cyc: break
    assert cyc
    parent={cyc[i]:cyc[(i+1)%4] for i in range(4)}
    queue=cyc[:]
    for u in queue:
        for v in sorted(a[u]):
            if v not in parent: parent[v]=u;queue.append(v)
    assert len(parent)==n
    out={tuple(sorted((u,v))):u for u,v in parent.items()}
    assert len(out)==n
    return out


def compile_data(n, edges, active, core_edges, q, rng):
    # core_edges is an edge subgraph of H, active includes its vertices.
    e=[tuple(sorted(x)) for x in edges]; g=[tuple(sorted(x)) for x in core_edges]
    inc=incident(n,g); tags=[]; table={}
    for v in range(n):
        for t in product(range(q),repeat=len(inc[v])):
            state=(v,t); tags.append(state)
            table[state]=rng.randrange(1,7) if v in active else 1
    own=owners(n,e); W=[[0]*len(tags) for _ in tags]
    for i,(u,a) in enumerate(tags):
        for j in range(i+1,len(tags)):
            v,b=tags[j]; edge=(u,v) # tags sorted by vertex
            if edge not in e: continue
            if edge in g:
                k=g.index(edge)
                if a[inc[u].index(k)] != b[inc[v].index(k)]: continue
            t=own.get(edge)
            value=table[(u,a)] if t==u else table[(v,b)] if t==v else 1
            W[i][j]=W[j][i]=value
    return tags,W,table,inc


def state_sum(g,active,q,table,inc,mod=None):
    out=0
    for labels in product(range(q),repeat=len(g)):
        value=1
        for v in active: value*=table[(v,tuple(labels[k] for k in inc[v]))]
        out+=value
    return out if mod is None else out%mod


def hom(n, edges, W, mod=None):
    """Sparse backtracking; every edge factor evaluated on assigning its second endpoint."""
    a=adj(n,edges); m=len(W); order=[]; pending=set(range(n))
    while pending:
        v=max(pending,key=lambda u:(len(a[u]&set(order)),len(a[u]),-u))
        order.append(v);pending.remove(v)
    prev=[[u for u in order[:i] if u in a[v]] for i,v in enumerate(order)]
    support=[{j for j,x in enumerate(row) if x} for row in W]
    assigned=[-1]*n
    def walk(i, val):
        if i==n: return val
        v=order[i]; p=prev[i]
        choices=set(range(m)) if not p else set.intersection(*(support[assigned[u]] for u in p))
        total=0
        for s in choices:
            assigned[v]=s; x=val
            for u in p: x*=W[assigned[u]][s]
            if mod is not None: x%=mod
            if x: total+=walk(i+1,x)
        return total if mod is None else total%mod
    return walk(0,1)


def mask(W,tags,subset):
    ok=[(subset>>v)&1 for v,t in tags]
    return [[W[i][j] if ok[i] and ok[j] else 0 for j in range(len(W))] for i in range(len(W))]


def signed_hom(n,e,tags,W,mod=None):
    out=0
    for S in range(1<<n):
        out+=(-1)**(n-S.bit_count())*hom(n,e,mask(W,tags,S),mod)
    return out if mod is None else out%mod


def lift(W, u=(1,1,-2), padding=0):
    m=len(W); k=len(u); N=m*k+padding
    return [[W[i//k][j//k]*u[i%k]*u[j%k] if i<m*k and j<m*k else 0 for j in range(N)] for i in range(N)]


def pow_sum_factor(n,e,u):
    a=adj(n,e); out=1
    for v in range(n): out*=sum(t**len(a[v]) for t in u)
    return out


def main():
    rng=Random(14051)
    for rigid in (False,True):
        if rigid:
            n,e=grid_extension(2); active=[0,1,3,4]; g=[(0,1),(3,4),(0,3),(1,4)]; aut=1
        else:
            n,e=grid(2,2); active=list(range(n)); g=e; aut=8
        for attempt in range(100):
            tags,W,table,inc=compile_data(n,e,active,g,2,rng)
            expected=state_sum(g,active,2,table,inc)
            if not rigid or all(expected%p for p in (2,3,5)): break
        assert not rigid or all(expected%p for p in (2,3,5))
        got=signed_hom(n,e,tags,W)
        assert got==aut*expected,(got,expected)
        print(f'tag extraction: rigid={rigid}, |V|={n}, colors={len(tags)}, Z={expected}, signed={got}, factor={aut}')
        if rigid:
            for p in (2,3,5):
                actual=signed_hom(n,e,tags,[[x%p for x in row] for row in W],p)
                assert actual==expected%p
                print(f'  characteristic {p}: direct modular evaluation = {actual}')
    # Exact nontrivial odd-degree stochastic lift, with one zero padding color.
    n,e=grid(2,3); W=[[0,2],[2,0]]; B=lift(W,padding=1); M=len(B)
    assert all(sum(row)==0 for row in B) and all(B[i][i]==0 for i in range(M))
    factor=pow_sum_factor(n,e,(1,1,-2))
    a=hom(n,e,W); b=hom(n,e,B)
    assert a and b==factor*a
    print(f'row-zero lift: |V|={n}, |E|={len(e)}, factor={factor}, hom={a}, lifted={b}')
    # Recover the leading coefficient of a rational affine pencil using finite differences.
    # Smaller 4-cycle keeps this check fast; every number is exact.
    n,e=grid(2,2); D=len(e); B=lift([[0,1],[1,0]],padding=1); M=len(B)
    lam=Q(1,4*M)
    A0=[[ (1-lam)/M + (lam if i==j else 0) for j in range(M)] for i in range(M)]
    t=Q(1,100*M*M)
    def pencil(k): return [[A0[i][j]+k*t*B[i][j] for j in range(M)] for i in range(M)]
    for k in range(D+1):
        A=pencil(k)
        assert all(sum(row)==1 for row in A)
        assert all(A[i][i]==A0[i][i] for i in range(M))
        assert all(Q(1,2*M)<x<Q(2,M) for row in A for x in row)
        assert max(sum(abs(A[i][j]-A0[i][j]) for j in range(M)) for i in range(M)) < lam
    delta=sum((-1)**(D-k)*comb(D,k)*hom(n,e,pencil(k)) for k in range(D+1))
    from math import factorial
    top=delta/(factorial(D)*t**D)
    assert top==hom(n,e,B)
    print(f'positive stochastic pencil: size={M}, leading coefficient={top}, row sums and diagonal exact, SPD norm certificate passed')
    # High-temperature Eulerian expansion for a balanced rank-one perturbation.
    n,e=grid(2,3); alpha=Q(1,100); M=2
    A=[[1+alpha,1-alpha],[1-alpha,1+alpha]]
    normalized=hom(n,e,A)/M**n
    even_sum=Q(0); leaves=0
    for S in range(1<<len(e)):
        selected=[edge for i,edge in enumerate(e) if S>>i&1]
        deg=[len(a) for a in adj(n,selected)]
        if all(d%2==0 for d in deg): even_sum+=alpha**len(selected)
        if 1 in deg: leaves+=1
    assert normalized==even_sum and normalized>=1+2*alpha**4
    print(f'cycle expansion: normalized={normalized}, leaf-containing subsets={leaves}, both square contributions verified')
    print('All exact finite checks passed. Imported lower bounds and literature priority are not tested.')

if __name__=='__main__': main()
