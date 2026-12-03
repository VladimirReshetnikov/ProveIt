#!/usr/bin/env python3
"""Finite exact checks of both directions of the block reduction.
No fast matrix multiplication backend or asymptotic theorem is tested here.
"""
from collections import Counter, defaultdict
from random import Random
from math import ceil, log2
import json
from profile import shapes, estimate

rng = Random(20261202)

def instance(n, edges, weights):
    # A path is (initial vertex, tuple of arrow IDs), preserving parallel arrows.
    out = [[] for _ in range(n)]
    for e, (u,v) in enumerate(edges):
        assert u < v
        out[u].append(e)
    paths = {}
    def visit(s, v, es, vs):
        paths[(s,es)] = vs
        for e in out[v]:
            t = edges[e][1]
            visit(s,t,es+(e,),vs+(t,))
    for s in range(n): visit(s,s,(),(s,))
    P = [0]*n; S = [0]*n
    for vs in paths.values():
        P[vs[-1]] += weights[vs[0]]
        S[vs[0]] += weights[vs[-1]]
    heavy = {e for e,(u,v) in enumerate(edges) if 2*P[u]>P[v] and 2*S[v]>S[u]}
    nxt = {edges[e][0]:e for e in heavy}
    pred = {edges[e][1]:e for e in heavy}
    assert len(nxt)==len(pred)==len(heavy)
    chains = []
    for v in range(n):
        if v in pred: continue
        vs=[v]; es=[]
        while vs[-1] in nxt:
            e=nxt[vs[-1]]; es.append(e); vs.append(edges[e][1])
        chains.append((vs,es))
    assert sorted(v for vs,_ in chains for v in vs)==list(range(n))
    E=[[] for _ in range(n)]; F=[[] for _ in range(n)]
    for p,vs in paths.items():
        if not p[1] or p[1][-1] not in heavy: E[vs[-1]].append(p)
        if not p[1] or p[1][0] not in heavy: F[vs[0]].append(p)
    def rectangles(lo,hi,dep=0):
        if hi-lo==1: return [(range(lo,hi),range(lo,hi),dep)]
        mid=(lo+hi)//2
        return [(range(lo,mid),range(mid,hi),dep)]+rectangles(lo,mid,dep+1)+rectangles(mid,hi,dep+1)
    blocks=[]
    for vs,es in chains:
        rect=rectangles(0,len(vs))
        for I,J1,d1 in rect:
            for J2,K,d2 in rect:
                J=sorted(set(J1)&set(J2))
                if not J: continue
                rows=[(i,p,a) for i in I for p in E[vs[i]] for a in range(weights[p[0]])]
                cols=[(k,p,b) for k in K for p in F[vs[k]] for b in range(weights[paths[p][-1]])]
                inner=[(j,c) for j in J for c in range(weights[vs[j]])]
                X=[[(p[0],p[1]+tuple(es[i:j]),a,c) for j,c in inner] for i,p,a in rows]
                Y=[[(vs[j],tuple(es[j:k])+p[1],c,b) for k,p,b in cols] for j,c in inner]
                Z=[[(p[0],p[1]+tuple(es[i:k])+q[1],a,b) for k,q,b in cols] for i,p,a in rows]
                blocks.append(((d1,d2),X,Y,Z))
    # Naive coefficients: all path cuts and each matrix-index contraction.
    coords=[]; terms=[]
    for (s,es),vs in paths.items():
        for a in range(weights[s]):
            for b in range(weights[vs[-1]]):
                z=(s,es,a,b); coords.append(z)
                for j,v in enumerate(vs):
                    for c in range(weights[v]):
                        terms.append(((s,es[:j],a,c),(v,es[j:],c,b),z))
    coordset=set(coords); D=len(coords)
    g=1+2*(D.bit_length()-1)
    assert all(1+sum(e not in heavy for e in p[1]) <= g for p in paths)
    groups=defaultdict(list); compiled=[]
    for num,(dep,X,Y,Z) in enumerate(blocks):
        for M in (X,Y,Z):
            flat=[k for row in M for k in row]; assert len(set(flat))==len(flat)
            assert set(flat)<=coordset
        group=groups[dep]; group.append(num)
        compiled.extend((X[i][j],Y[j][k],Z[i][k]) for i in range(len(X)) for j in range(len(Y)) for k in range(len(Y[0])))
    assert Counter(terms)==Counter(compiled)
    # Coordinate ledgers from the original paper.
    ell=1+max((max(dep) for dep in groups), default=0)
    assert sum(len(X)*len(X[0]) for _,X,Y,Z in blocks)<=D*ell
    assert sum(len(Y)*len(Y[0]) for _,X,Y,Z in blocks)<=D*ell
    assert sum(len(Z)*len(Z[0]) for _,X,Y,Z in blocks)<=D*g*(2*ell-1)
    return D, terms, blocks, groups, g

def solve(A,b,p):
    """Unique solution of tall matrix over prime field, or None if rank deficient."""
    n=len(A[0]); B=[[x%p for x in row]+[y%p] for row,y in zip(A,b)]
    for c in range(n):
        pivot=next((r for r in range(c,len(B)) if B[r][c]),None)
        if pivot is None: return None
        B[c],B[pivot]=B[pivot],B[c]
        inv=pow(B[c][c],-1,p); B[c]=[v*inv%p for v in B[c]]
        for r in range(len(B)):
            if r!=c and B[r][c]:
                q=B[r][c]; B[r]=[(a-q*d)%p for a,d in zip(B[r],B[c])]
    assert all(not any(row[:-1]) and row[-1]==0 for row in B[n:])
    return [B[i][-1] for i in range(n)]

def verify_case(n,edges,weights,report):
    D,terms,blocks,groups,g=instance(n,edges,weights)
    d2,h2,sh2=shapes(weights,edges)
    assert d2==D and Counter(sh2)==Counter((len(X),len(Y),len(Y[0])) for _,X,Y,Z in blocks)
    # Reverse labels to check that the compact compiler does not require topological IDs.
    d3,h3,sh3=shapes(weights[::-1],[(n-1-u,n-1-v) for u,v in edges])
    assert (d2,h2,Counter(sh2))==(d3,h3,Counter(sh3))
    assert estimate(weights,edges)['profile_lower']>=1
    report['compact_profile_checks']+=2
    report['quivers']+=1; report['coordinates']+=D; report['symbolic_cut_terms']+=len(terms)
    report['rectangular_blocks']+=len(blocks); report['depth_groups']+=len(groups)
    for dep,ids in groups.items():
        xowner={}; yowner={}; zowners=defaultdict(list)
        for i in ids:
            _,X,Y,Z=blocks[i]
            for row in X:
                for x in row: assert x not in xowner; xowner[x]=i
            for row in Y:
                for y in row: assert y not in yowner; yowner[y]=i
            for row in Z:
                for z in row: zowners[z].append(i)
        active=[(x,y,z,xowner[x]) for x,y,z in terms if x in xowner and y in yowner]
        assert all(xowner[x]==yowner[y] and xowner[x] in zowners[z] for x,y,z,_ in active)
        assert len(active)==sum(len(blocks[i][1])*len(blocks[i][2])*len(blocks[i][2][0]) for i in ids)
        assert all(len(os)==len(set(os)) and len(os)<=g for os in zowners.values())
        maxg=max(map(len,zowners.values())); report['max_output_collision']=max(report['max_output_collision'],maxg)
        K=4*(maxg+ceil(log2(D+1)))
        for p in (2,3,5,101):
            xv={x:rng.randrange(p) for x in xowner}; yv={y:rng.randrange(p) for y in yowner}
            expected={}
            for i in ids:
                _,X,Y,Z=blocks[i]
                for r,row in enumerate(Z):
                    for c,z in enumerate(row):
                        expected[i,z]=sum(xv[X[r][j]]*yv[Y[j][c]] for j in range(len(Y)))%p
            # Independently generate masks, verify every small system has full rank.
            for attempt in range(100):
                masks=[{i:rng.randrange(2) for i in ids} for _ in range(K)]
                As={z:[[m[i] for i in os] for m in masks] for z,os in zowners.items()}
                if all(solve(A,[0]*K,p) is not None for A in As.values()): break
            else: raise AssertionError('mask search failed')
            answers=[]
            for mask in masks:
                ans=defaultdict(int)
                for x,y,z,i in active:
                    ans[z]=(ans[z]+mask[i]*xv[x]*yv[y])%p
                answers.append(ans)
            for z,os in zowners.items():
                got=solve(As[z],[a[z] for a in answers],p)
                assert got==[expected[i,z] for i in os]
                report['recovered_block_output_coordinates']+=len(os)
            report['field_group_checks']+=1
            report['masked_original_products']+=K

def main():
    report=Counter({k:0 for k in ('quivers','coordinates','symbolic_cut_terms','rectangular_blocks','depth_groups','max_output_collision','recovered_block_output_coordinates','field_group_checks','masked_original_products')})
    cases=[(1,[],[1]),(1,[],[3]),(5,[],[1,2,1,3,1]),(6,[(i,i+1) for i in range(5)],[1]*6),
           (5,[(0,1),(0,1),(1,2),(1,3),(2,4),(3,4)],[2,1,2,1,2]),
           (12,[(i,i+1) for i in range(11)]+[(2,8)],[1]*12),
           (8,[(0,3),(1,3),(2,3),(3,4),(4,5),(5,6),(5,7)],[1]*8)]
    for _ in range(70):
        n=rng.randint(2,6); edges=[]
        for i in range(n):
            for j in range(i+1,n):
                if rng.random()<.32:
                    edges.append((i,j))
                    if rng.random()<.15: edges.append((i,j))
        cases.append((n,edges,[rng.randint(1,2) for _ in range(n)]))
    for case in cases: verify_case(*case,report)
    report=dict(report); report['prime_fields']=[2,3,5,101]; report['seed']=20261202; report['status']='PASS'
    print(json.dumps(report,indent=2,sort_keys=True))
if __name__=='__main__': main()
