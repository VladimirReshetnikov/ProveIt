#!/usr/bin/env python3
"""Exact small-instance audit; NOT the fast upstream clique algorithm."""
from itertools import combinations, permutations, product
from math import prod, factorial, comb, lcm
from fractions import Fraction as F
from collections import defaultdict
from random import Random


def subs(xs, limit=None):
    xs = tuple(xs)
    for k in range(min(len(xs), limit if limit is not None else len(xs))+1):
        yield from combinations(xs,k)


def sign(seq):
    return (-1)**sum(a>b for i,a in enumerate(seq) for b in seq[i+1:])


def matprod(U,V):
    return [[sum(a*b for a,b in zip(u,v)) for v in V] for u in U]


def det(A,I,J):
    return sum(sign(p)*prod(A[i][j] for i,j in zip(I,p)) for p in permutations(J))


def hc(A):
    n=len(A)
    return sum(prod(A[i][j] for i,j in zip((0,)+p,p+(0,)))
               for p in permutations(range(1,n)))


def add(S,D):
    return [[a+b for a,b in zip(s,d)] for s,d in zip(S,D)]


def pairs(n,r):
    for I in subs(range(1,n),r):
        for J in combinations(range(1,n),len(I)):
            yield I,J


def red_matchings(S,R):
    """Partial matching enumeration, independently of arc-state grouping."""
    def rec(k,used,arcs,w):
        if k==len(R):
            yield tuple(arcs),w
            return
        i=R[k]
        yield from rec(k+1,used,arcs,w)
        for j in R:
            if j not in used and S[i][j]:
                yield from rec(k+1,used|{j},arcs+[(i,j)],w*S[i][j])
    return rec(0,set(),[],1)


def poly_linear_mul(poly, vec, off):
    out=defaultdict(int)
    for ex,w in poly.items():
        for j,v in enumerate(vec):
            if v:
                z=list(ex); z[off+j]+=1
                out[tuple(z)]+=w*v
    return {a:b for a,b in out.items() if b}


def reference_poly(S,U,V):
    """Direct determinant expansion and symbolic partial permanents."""
    n,r=len(S),len(U[0]); D=matprod(U,V)
    P=defaultdict(int)
    for B in subs(range(1,n)):
        R=tuple(i for i in range(n) if i not in B)
        red=defaultdict(int)
        for M,w in red_matchings(S,R):
            rows={i for i,j in M}; cols={j for i,j in M}
            p={(0,)*(2*r):w}
            for i in R:
                if i not in rows: p=poly_linear_mul(p,U[i],0)
                if i not in cols: p=poly_linear_mul(p,V[i],r)
            for z,a in p.items(): red[z]+=a
        coeff=0
        for I in subs(B,r):
            for J in combinations(B,len(I)):
                minor=det(D,I,J)
                if not minor: continue
                rows=tuple(i for i in B if i not in I)
                cols=tuple(i for i in B if i not in J)
                for p in permutations(cols):
                    perm=dict(zip(I,J)); perm.update(zip(rows,p))
                    coeff+=minor*sign([perm[i] for i in B])*prod(S[i][j] for i,j in zip(rows,p))
        coeff*=(-1)**len(B)
        for z,a in red.items(): P[z]+=coeff*a
    return {z:a for z,a in P.items() if a}


def functional(P,r):
    return sum(w*prod(factorial(k) for k in z[:r]) for z,w in P.items() if z[:r]==z[r:])


def eval_poly(P,x,y):
    return sum(w*prod(t**k for t,k in zip(x+y,z)) for z,w in P.items())


def shuffle(h):
    k=len(h)
    return (-1)**sum(h[i][j]*h[ii][jj] for i in range(k) for ii in range(i+1,k)
                     for j in range(k) for jj in range(j))


def local_sign(blue,groups,i,K):
    """blue = arc records (unique id, source, target)."""
    outgoing=sorted((a for a in blue if groups[a[1]]==i),key=lambda a:a[1])
    incoming=sorted((a for a in blue if groups[a[2]]==i),key=lambda a:(groups[a[1]],a[0]))
    row=tuple(sum(groups[a[2]]==j for a in outgoing)%2 for j in range(K))
    a=sign([(groups[e[2]],e[0]) for e in outgoing])
    b=sign([e[2] for e in incoming])
    return row,a*b


def high_branches(arcs,high):
    """Yield fixed colors and labels (0 absent, 1 red, 2 blue)."""
    options=[]
    for v in high:
        outs=[e for e,i,j in arcs if i==v]
        ins=[e for e,i,j in arcs if j==v]
        options.append(list(product((1,2),[None]+outs,[None]+ins)))
    for choices in product(*options):
        colors={}; labels={}; good=True
        for v,(c,o,p) in zip(high,choices):
            colors[v]=c
            if v==0 and c==2: good=False; break
            for e,i,j in arcs:
                if i!=v and j!=v: continue
                if i==v and j==v and ((e==o)!=(e==p)):
                    good=False; break
                val=c if (i==v and e==o) or (j==v and e==p) else 0
                if e in labels and labels[e]!=val:
                    good=False; break
                labels[e]=val
            if not good: break
        if good: yield colors,labels


def group_eval(S,U,V,x,y,groups,degree_cut=10**6,mod=None):
    """Exact grouped contraction; exhaustive crossing-state/parity backend.

    Sparse arc states shared at both endpoints. Local table entries accumulated
    by parity row instead of enumerating zero rows of the full parity matrix.
    """
    n,r=len(S),len(U[0]); K=max(groups)+1
    D=matprod(U,V)
    arcs=[(i*n+j,i,j) for i in range(n) for j in range(n) if S[i][j]]
    degree=[sum((i==v)+(j==v) for _,i,j in arcs) for v in range(n)]
    high=tuple(v for v in range(n) if degree[v]>degree_cut)
    inactive={v for v in range(n) if not degree[v]}
    us=[sum(a*b for a,b in zip(u,x)) for u in U]
    vs=[sum(a*b for a,b in zip(v,y)) for v in V]
    internal=[[] for _ in range(K)]; crossing=[]
    free=[e for e in arcs if e[1] not in high and e[2] not in high]
    for e in free:
        if groups[e[1]]==groups[e[2]]: internal[groups[e[1]]].append(e)
        else: crossing.append(e)
    vertices=[[v for v in range(n) if groups[v]==i] for i in range(K)]
    total=0
    for I,J in pairs(n,r):
        minor=det(D,I,J)
        if not minor: continue
        if any((v in I)!=(v in J) for v in inactive): continue
        artificial=[(n*n+k,i,j) for k,(i,j) in enumerate(zip(I,J))]
        forced={v:2 for v in set(I)|set(J)}; forced[0]=1
        forced.update({v:2 if v in I else 1 for v in inactive})
        for hc_colors,fixed in high_branches(arcs,high):
            if any(v in forced and forced[v]!=c for v,c in hc_colors.items()): continue
            colors_fixed={**forced,**hc_colors}
            for cross_states in product(range(3),repeat=len(crossing)):
                shared={**fixed,**dict(zip((e[0] for e in crossing),cross_states))}
                factors=[]
                for g in range(K):
                    local=defaultdict(int)
                    free_colors=[v for v in vertices[g] if v not in colors_fixed]
                    relevant=[e for e in arcs if groups[e[1]]==g or groups[e[2]]==g]
                    fa=[e for e in artificial if groups[e[1]]==g or groups[e[2]]==g]
                    for states in product(range(3),repeat=len(internal[g])):
                        labels={**shared,**dict(zip((e[0] for e in internal[g]),states))}
                        selected=[(e,i,j,labels[e]) for e,i,j in relevant if labels[e]]
                        blue=[(e,i,j) for e,i,j,c in selected if c==2]+fa
                        row,ls=local_sign(blue,groups,g,K)
                        for cs in product((1,2),repeat=len(free_colors)):
                            colors={**colors_fixed,**dict(zip(free_colors,cs))}
                            weight=ls; valid=True
                            for v in vertices[g]:
                                c=colors[v]
                                outs=[(e,i,j,t) for e,i,j,t in selected if i==v]
                                ins=[(e,i,j,t) for e,i,j,t in selected if j==v]
                                if any(t!=c for e,i,j,t in outs+ins): valid=False; break
                                ao=sum(i==v for e,i,j in fa); ai=sum(j==v for e,i,j in fa)
                                if c==2:
                                    if len(outs)+ao!=1 or len(ins)+ai!=1: valid=False; break
                                    weight*=-1
                                else:
                                    if ao or ai or len(outs)>1 or len(ins)>1: valid=False; break
                                    if not outs: weight*=us[v]
                                    if not ins: weight*=vs[v]
                                weight*=prod(S[i][j] for e,i,j,t in outs)
                            if valid:
                                local[row]+=weight
                                if mod: local[row]%=mod
                    factors.append([(h,w) for h,w in local.items() if w])
                    if not factors[-1]: break
                if len(factors)!=K: continue
                for entry in product(*factors):
                    h=tuple(z[0] for z in entry)
                    total+=minor*shuffle(h)*prod(z[1] for z in entry)
                    if mod: total%=mod
    return total


def simplex(n,r):
    if r==0:
        yield ()
    else:
        for a in range(n+1):
            for tail in simplex(n-a,r-1): yield (a,)+tail


def newton_basis(a):
    """Coefficients of product of binomial polynomials, exact rationals."""
    p={():F(1)}
    for k in a:
        q=[F(1)]
        for j in range(k):
            nxt=[F(0)]*(len(q)+1)
            for t,v in enumerate(q): nxt[t]-=j*v; nxt[t+1]+=v
            q=nxt
        q=[v/factorial(k) for v in q]
        p={z+(i,):v*w for z,v in p.items() for i,w in enumerate(q) if v*w}
    return p


def interpolated_functional(n,r,values):
    A=list(simplex(n,r)); basis={a:newton_basis(a) for a in A}
    differences={a:[(b,(-1)**(sum(a)-sum(b))*prod(comb(i,j) for i,j in zip(a,b)))
                    for b in A if all(j<=i for i,j in zip(a,b))] for a in A}
    ans=F(0)
    for a,b in product(A,repeat=2):
        c=sum(w*t*values[u,v] for u,w in differences[a] for v,t in differences[b])
        if c:
            ans+=c*sum(w*basis[b].get(z,0)*prod(factorial(k) for k in z) for z,w in basis[a].items())
    return ans


def run():
    rng=Random(20261201); checks=defaultdict(int)
    for n in range(1,15):
        for _ in range(35):
            B=sorted(rng.sample(range(n),rng.randrange(n+1)))
            p=rng.sample(B,len(B)); groups=[rng.randrange(4) for i in range(n)]
            blue=[(e,i,j) for e,(i,j) in enumerate(zip(B,p))]
            rows,signs=zip(*(local_sign(blue,groups,g,4) for g in range(4)))
            assert shuffle(rows)*prod(signs)==sign(p)
            checks['block permutation signs']+=1
    cases=[]
    for n in range(1,6):
        for r in range(3):
            for rep in range(7):
                S=[[rng.randrange(-2,3) if rng.random()<.30 else 0 for j in range(n)] for i in range(n)]
                U=[[rng.randrange(-2,3) for _ in range(r)] for i in range(n)]
                V=[[rng.randrange(-2,3) for _ in range(r)] for i in range(n)]
                P=reference_poly(S,U,V)
                assert functional(P,r)==hc(add(S,matprod(U,V)))
                checks['symbolic identity vs Hamiltonian enumeration']+=1
                cases.append((S,U,V,P))
    for S,U,V,P in cases:
        n,r=len(S),len(U[0]); x=tuple(rng.randrange(-2,3) for _ in range(r)); y=tuple(rng.randrange(-2,3) for _ in range(r))
        groups=[rng.randrange(min(3,n)) for _ in range(n)]
        expected=eval_poly(P,x,y)
        assert group_eval(S,U,V,x,y,groups)==expected
        checks['grouped contraction vs symbolic evaluation']+=1
        assert group_eval(S,U,V,x,y,groups,degree_cut=2,mod=101)==expected%101
        checks['high-degree conditioning and mod 101']+=1
    for S,U,V,P in cases:
        n,r=len(S),len(U[0])
        if n>3 or r>1: continue
        A=list(simplex(n,r)); values={(x,y):eval_poly(P,x,y) for x,y in product(A,repeat=2)}
        assert interpolated_functional(n,r,values)==functional(P,r)
        checks['simplex interpolation']+=1
    for n in range(2,5):
        for _ in range(5):
            r=2
            S=[[F(rng.randrange(-2,3),rng.randrange(1,6)) if rng.random()<.25 else F(0) for j in range(n)] for i in range(n)]
            U=[[F(rng.randrange(-2,3),rng.randrange(1,6)) for _ in range(r)] for i in range(n)]
            V=[[F(rng.randrange(-2,3),rng.randrange(1,6)) for _ in range(r)] for i in range(n)]
            ds,du,dv=[prod(z.denominator for row in a for z in row) for a in (S,U,V)]
            q=ds*du*dv
            scaled=lambda a,d:[[int(z*d) for z in row] for row in a]
            P=reference_poly(scaled(S,q),scaled(U,du),scaled(V,ds*dv))
            assert F(functional(P,r),q**n)==hc(add(S,matprod(U,V)))
            checks['rational scaling']+=1
    for n in range(2,7):
        for _ in range(3):
            S=[[0 if rng.random()>.22 else -1 for j in range(n)] for i in range(n)]
            U=V=[[1] for i in range(n)]
            P=reference_poly(S,U,V)
            assert functional(P,1)==hc(add(S,matprod(U,V)))
            checks['dense complements']+=1
    # Exercise actual grouped evaluations at every interpolation point.
    S=[[0,-1,0],[2,0,0],[0,1,0]]; U=[[1],[-2],[3]]; V=[[2],[1],[-1]]
    A=list(simplex(3,1)); values={(x,y):group_eval(S,U,V,x,y,[0,1,0],degree_cut=2) for x,y in product(A,repeat=2)}
    assert interpolated_functional(3,1,values)==hc(add(S,matprod(U,V)))
    checks['end-to-end grouped interpolation']+=1
    for key,count in checks.items(): print(f'{key}: {count} passed')
    print(f'TOTAL: {sum(checks.values())} passed')
    print('No fast clique solver or Lean kernel replay is implemented or tested.')

if __name__=='__main__': run()
