#!/usr/bin/env python3
"""Small-instance reference: exact symbolic Pfaffian, independent local determinant
oracle, pinning, finite-group labels. Not an implementation of the imported PIT.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product, combinations
from random import Random
import json

@dataclass(frozen=True)
class Local:
    matrix: tuple
    mandatory: tuple
    optional: tuple
@dataclass(frozen=True)
class Edge:
    u: int; a: int; v: int; b: int
    tu: int; tv: int
    labels: tuple
@dataclass(frozen=True)
class Network:
    locals: tuple
    edges: tuple
    moduli: tuple

def add(a,b,mods): return tuple((x+y)%m for x,y,m in zip(a,b,mods))
def sub(a,b,mods): return tuple((x-y)%m for x,y,m in zip(a,b,mods))
def zero(mods): return tuple(0 for _ in mods)

def determinant(A):
    A=[list(map(Fraction,r)) for r in A]; n=len(A); d=Fraction(1)
    for j in range(n):
        p=next((i for i in range(j,n) if A[i][j]),None)
        if p is None: return Fraction(0)
        if p!=j: A[p],A[j]=A[j],A[p]; d=-d
        t=A[j][j]; d*=t
        for i in range(j+1,n):
            q=A[i][j]/t
            for k in range(j+1,n): A[i][k]-=q*A[j][k]
            A[i][j]=0
    return d

def local_ok(L,ports):
    for bits in product((0,1),repeat=len(L.optional)):
        S=sorted(set(ports)|set(L.mandatory)|{j for j,b in zip(L.optional,bits) if b})
        if len(S)%2==0 and determinant([[L.matrix[i][j] for j in S] for i in S]): return True
    return False

def brute(N):
    out={}
    for bits in product((0,1),repeat=len(N.edges)):
        sets=[set() for _ in N.locals]; g=zero(N.moduli)
        for e,x in zip(N.edges,bits):
            if x^e.tu: sets[e.u].add(e.a)
            if x^e.tv: sets[e.v].add(e.b)
            g=add(g,e.labels[x],N.moduli)
        if all(local_ok(L,S) for L,S in zip(N.locals,sets)):
            out.setdefault(g,set()).add(bits)
    return out

def compile_network(N, sparse=True):
    # Each entry is list of (coefficient, bitmask of unique tags, group label).
    # Bitmask representation is valid because a matching never repeats a tag.
    mods=N.moduli; z=zero(mods); offsets=[]; D=0
    for L in N.locals: offsets.append(D); D+=len(L.matrix)
    internal=D; table={}; tags=[]; baseline=z; info=[]; dummies=[]
    def edge(a,b,c,tag=None,g=z):
        if not c: return None
        if a>b: a,b,c=b,a,-c
        mask=0
        if tag is not None:
            mask=1<<len(tags); tags.append(tag)
        table.setdefault((a,b),[]).append((Fraction(c),mask,g)); return mask
    for k,L in enumerate(N.locals):
        off=offsets[k]
        for i,j in combinations(range(len(L.matrix)),2): edge(off+i,off+j,L.matrix[i][j])
    U=0
    for i,e in enumerate(N.edges):
        a=offsets[e.u]+e.a; b=offsets[e.v]+e.b
        if e.tu==e.tv:
            baseline=add(baseline,e.labels[1-e.tu],mods)
            t=edge(a,b,1,('edge',i,e.tu),sub(e.labels[e.tu],e.labels[1-e.tu],mods))
            info.append((e.tu,t,None))
        else:
            p=D; D+=1; U+=1
            t=edge(a,p,1,('edge',i,e.tu),e.labels[e.tu]); s=edge(b,p,1,('edge',i,e.tv),e.labels[e.tv])
            info.append((e.tu,t,s))
    for k,L in enumerate(N.locals):
        for j in L.optional:
            p=D; D+=1; dummies.append(p)
            edge(offsets[k]+j,p,1,('optional',k,j))
    if (sum(len(L.mandatory) for L in N.locals)+U)%2:
        dummies.append(D); D+=1
    if sparse:
        blocks=[[p] for p in dummies]
        for i in range(len(blocks)-1):
            a,b=D,D+1; D+=2; blocks[i].append(a); blocks[i+1].append(b)
            edge(a,b,1,('link',i))
        for block in blocks:
            for a,b in combinations(block,2): edge(a,b,1,('pool',a,b))
    else:
        for a,b in combinations(dummies,2): edge(a,b,1,('pool',a,b))
    assert D%2==0
    return D,table,baseline,info,tags

def pf_poly(D,table,mods):
    z=zero(mods)
    @lru_cache(None)
    def rec(S):
        if not S: return {(0,z):Fraction(1)}
        a,*rest=S; out={}
        for j,b in enumerate(rest):
            S2=tuple(rest[:j]+rest[j+1:]); sign=(-1)**j
            for c,tag,g in table.get((a,b),[]):
                for (mask,h),val in rec(S2).items():
                    assert not(mask&tag)
                    key=(mask|tag,add(g,h,mods)); out[key]=out.get(key,0)+sign*c*val
        return {k:v for k,v in out.items() if v}
    return rec(tuple(range(D)))

def compiled_support(N, sparse=True):
    D,T,b,info,tags=compile_network(N,sparse); P=pf_poly(D,T,N.moduli); out={}
    for (mask,g),c in P.items():
        bits=[]
        for t,a,s in info:
            if s is not None: assert bool(mask&a)!=bool(mask&s)
            bits.append(t if mask&a else 1-t)
        out.setdefault(add(g,b,N.moduli),set()).add(tuple(bits))
    return out,len(P)

def pin(N,index,x):
    e=N.edges[index]; drop=[set() for _ in N.locals]; promote=[set() for _ in N.locals]
    for v,j,t in [(e.u,e.a,e.tu),(e.v,e.b,e.tv)]:
        (promote if x^t else drop)[v].add(j)
    new=[]; maps=[]
    for k,L in enumerate(N.locals):
        J=[i for i in range(len(L.matrix)) if i not in drop[k]]; m={i:j for j,i in enumerate(J)}; maps.append(m)
        new.append(Local(tuple(tuple(L.matrix[i][j] for j in J) for i in J),tuple(m[i] for i in sorted(set(L.mandatory)|promote[k])),tuple(m[i] for i in L.optional)))
    edges=tuple(Edge(f.u,maps[f.u][f.a],f.v,maps[f.v][f.b],f.tu,f.tv,f.labels) for k,f in enumerate(N.edges) if k!=index)
    return Network(tuple(new),edges,N.moduli),e.labels[x]

def make_random(r):
    n=r.randint(1,4); m=r.randint(0,4) if n>1 else 0; mods=r.choice([(2,),(3,),(2,3),(1,)])
    counts=[0]*n; es=[]
    for _ in range(m):
        u,v=r.sample(range(n),2); a,b=counts[u],counts[v]; counts[u]+=1; counts[v]+=1
        es.append(Edge(u,a,v,b,r.randrange(2),r.randrange(2),tuple(tuple(r.randrange(q) for q in mods) for _ in range(2))))
    L=[]
    for d in counts:
        p=r.randrange(2); q=r.randrange(2); k=d+p+q; A=[[0]*k for _ in range(k)]
        for i,j in combinations(range(k),2): A[i][j]=r.choice([0,0,1,-1,2,Fraction(1,2)]); A[j][i]=-A[i][j]
        L.append(Local(tuple(map(tuple,A)),tuple(range(d,d+p)),tuple(range(d+p,k))))
    return Network(tuple(L),tuple(es),mods)

def skew_matroid(A,mandatory):
    r=len(A); n=len(A[0]) if r else 0; D=n+r; K=[[0]*D for _ in range(D)]
    for i in range(r):
        for j in range(n): K[j][n+i]=A[i][j]; K[n+i][j]=-A[i][j]
    return Local(tuple(map(tuple,K)),tuple(range(n,D)) if mandatory else (),() if mandatory else tuple(range(n,D)))

def main():
    r=Random(20261202); count=0; pins=0; terms=0; feasible=0; pool_crosschecks=0; group_types=set(); odd_pool=0
    for _ in range(300):
        N=make_random(r); expected=brute(N); actual,k=compiled_support(N); assert actual==expected,(N,actual,expected)
        count+=1; terms+=k; feasible+=bool(expected); group_types.add(N.moduli)
        dense,k_dense=compiled_support(N,False); assert dense==actual and k_dense>=k; pool_crosschecks+=1
        odd_pool+=(sum(len(L.mandatory) for L in N.locals)+sum(e.tu!=e.tv for e in N.edges))%2
        for i,e in enumerate(N.edges):
            for x in range(2):
                R,delta=pin(N,i,x); got,_=compiled_support(R); got={add(g,delta,N.moduli):{b[:i]+(x,)+b[i:] for b in B} for g,B in got.items()}
                want={g:{b for b in B if b[i]==x} for g,B in expected.items()}; want={g:B for g,B in want.items() if B}
                assert got==want; pins+=1
    # Every subset of these two represented matroids; test independent and basis modes.
    matroid_cases=0
    for _ in range(30):
        A=[[r.randint(-2,2) for j in range(4)] for i in range(2)]
        B=[[r.randint(-2,2) for j in range(4)] for i in range(2)]
        for mandatory in [False,True]:
            es=tuple(Edge(0,j,1,j,0,0,((0,0),(1,j%3))) for j in range(4))
            N=Network((skew_matroid(A,mandatory),skew_matroid(B,mandatory)),es,(5,3))
            expected={}
            for bits in product((0,1),repeat=4):
                S=[j for j,b in enumerate(bits) if b]; k=len(S)
                if mandatory and k!=2: continue
                if k>2: continue
                ok=all(any(determinant([[X[i][j] for j in S] for i in R]) for R in combinations(range(2),k)) for X in (A,B))
                if ok: expected.setdefault((k,sum(j%3 for j in S)%3),set()).add(bits)
            got,_=compiled_support(N); assert got==expected; matroid_cases+=1
    # Cancellation within a local minor must be preserved, not treated as mere graph matching.
    K=((0,1,1,0),(-1,0,0,1),(-1,0,0,1),(0,-1,-1,0)) # Pf = 1-1 = 0
    N=Network((Local(K,(0,1,2,3),()),),(),(1,)); assert compiled_support(N)[0]==brute(N)=={}
    # Two projected odd sets can use the global pool even when no local pool could.
    J=((0,1),(-1,0)); N=Network((Local(J,(0,),(1,)),Local(J,(0,),(1,))),(),(1,)); assert compiled_support(N)[0]==brute(N)=={(0,):{()}}
    # Odd total optional selection: one slack vertex is indispensable.
    N=Network((Local(J,(0,),(1,)),),(),(1,)); assert compiled_support(N)[0]==brute(N)=={(0,):{()}}
    # Test parity-chain completion counts directly, for every terminal subset up to 9.
    parity_cases=0
    for n in range(10):
        blocks=[[i] for i in range(n)]; links=[]; D=n
        for i in range(n-1):
            a,b=D,D+1; D+=2; blocks[i].append(a); blocks[i+1].append(b); links.append((a,b))
        adj={tuple(sorted(e)) for e in links}
        for block in blocks: adj.update(tuple(sorted(e)) for e in combinations(block,2))
        @lru_cache(None)
        def matchcount(S):
            if not S: return 1
            a,*R=S
            return sum(matchcount(tuple(R[:i]+R[i+1:])) for i,b in enumerate(R) if (a,b) in adj)
        for bits in product((0,1),repeat=n):
            S=tuple([i for i,x in enumerate(bits) if x]+list(range(n,D)))
            assert matchcount(S)==(sum(bits)%2==0); parity_cases+=1
    print(json.dumps(dict(seed=20261202,random_networks=count,feasible_networks=feasible,nonzero_tagged_monomials=terms,pinning_checks=pins,matroid_cases=matroid_cases,pool_crosschecks=pool_crosschecks,exhaustive_parity_chain_patterns=parity_cases,odd_pool_instances=odd_pool,group_types=sorted(group_types),special_cases=3,status='PASS',scope='Finite exact tests only; no fast PIT implementation.'),indent=2))
if __name__=='__main__': main()
