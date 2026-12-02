#!/usr/bin/env python3
"""Finite combinatorial tests for the grid-matching construction. Standard library only."""
from itertools import product, permutations, combinations
from collections import Counter
from pathlib import Path
import math, random, json

ROOT = Path(__file__).resolve().parents[1]

def grid(d,k): return list(product(range(k), repeat=d))
def edge(a,b): return tuple(sorted((a,b)))
def sqdist(a,b): return sum((x-y)**2 for x,y in zip(a,b))
def hungarian(c):
    """Square integer minimum assignment, O(n^3); ties resolved by iteration order."""
    n=len(c); u=[0]*(n+1); v=[0]*(n+1); p=[0]*(n+1); way=[0]*(n+1)
    for i in range(1,n+1):
        p[0]=i; j0=0; minv=[math.inf]*(n+1); used=[False]*(n+1)
        while True:
            used[j0]=True; i0=p[j0]; delta=math.inf; j1=0
            for j in range(1,n+1):
                if not used[j]:
                    cur=c[i0-1][j-1]-u[i0]-v[j]
                    if cur<minv[j]: minv[j]=cur; way[j]=j0
                    if minv[j]<delta: delta=minv[j]; j1=j
            for j in range(n+1):
                if used[j]: u[p[j]]+=delta; v[j]-=delta
                else: minv[j]-=delta
            j0=j1
            if p[j0]==0: break
        while j0:
            j1=way[j0]; p[j0]=p[j1]; j0=j1
    ans=[None]*n
    for j in range(1,n+1): ans[p[j]-1]=j-1
    assert sorted(ans)==list(range(n))
    return ans

def match_classes(X, classes, brute=False):
    classes=sorted([sorted(g) for g in classes if g], key=lambda g:g[0]); N=len(X); h=N//2
    assert 2<=len(classes)<=3 and all(len(g)<=h for g in classes)
    assert sorted(x for g in classes for x in g)==list(range(N))
    if len(classes)==2: sizes=[(0,1,h)]
    else:
        a,b,c=map(len,classes); sizes=[(0,1,h-c),(0,2,h-b),(1,2,h-a)]
    offset=[0]*len(classes); M=[]
    for i,j,m in sizes:
        if not m: continue
        aa=classes[i][offset[i]:offset[i]+m]; bb=classes[j][offset[j]:offset[j]+m]
        offset[i]+=m; offset[j]+=m
        costs=[[sqdist(X[x],X[y]) for y in bb] for x in aa]; perm=hungarian(costs)
        opt=sum(costs[i][j] for i,j in enumerate(perm))
        if brute: assert opt==min(sum(costs[i][j] for i,j in enumerate(p)) for p in permutations(range(m)))
        M.extend(edge(x,bb[y]) for x,y in zip(aa,perm))
    assert offset==list(map(len,classes))
    assert sorted(x for e in M for x in e)==list(range(N))
    cl={x:i for i,g in enumerate(classes) for x in g}
    assert all(cl[x]!=cl[y] for x,y in M)
    return tuple(sorted(M))

def crossing(M, mask): return sum(((mask>>x)&1)!=((mask>>y)&1) for x,y in M)
def mean_length(X,k,M): return sum(math.sqrt(sqdist(X[x],X[y]))/k for x,y in M)/len(M)

def centroid_groups(N, cuts):
    full=(1<<N)-1; h=N//2
    fam={full,*[1<<i for i in range(N)]}
    fam.update(full^a if a&1 else a for a in cuts)
    # All oriented sides and singletons form a laminar family.
    P=min((a for a in fam if a.bit_count()>h),key=lambda x:(x.bit_count(),x))
    proper=[a for a in fam if a!=P and (a&P)==a]
    groups=[a for a in proper if not any(a!=b and (a&b)==a for b in proper)]
    if P!=full: groups.append(full^P)
    while len(groups)>3:
        groups.sort(key=lambda a:(a.bit_count(),a)); groups=[groups[0]|groups[1],*groups[2:]]
    assert all(0<a.bit_count()<=h for a in groups) and sum(a.bit_count() for a in groups)==N
    assert all(not(a&b) for a,b in combinations(groups,2))
    for a in cuts:
        b=full^a
        assert any(((a&g)==a and a.bit_count()<=h) or ((b&g)==b and b.bit_count()<=h) for g in groups)
    return [[i for i in range(N) if (a>>i)&1] for a in groups]

def binary_trees(N):
    """Every unrooted binary tree with leaves 0,...,N-1, once, by insertion."""
    trees=[tuple([(-1,0),(-1,1),(-1,2)])]
    for leaf in range(3,N):
        z=-(leaf-1); new=[]
        for es in trees:
            for i,(a,b) in enumerate(es):
                new.append(tuple(sorted([*es[:i],*es[i+1:],edge(a,z),edge(b,z),edge(z,leaf)])))
        trees=new
    return trees

def tree_cuts(es,N):
    adj={}
    for a,b in es: adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    cuts=[]
    def visit(v,parent):
        mask=(1<<v) if v>=0 else 0
        for w in adj[v]:
            if w!=parent: mask|=visit(w,v)
        if parent is not None: cuts.append(mask)
        return mask
    assert visit(0,None)==(1<<N)-1
    return cuts

def color_tests(d,k,exhaustive,samples=400):
    X=grid(d,k); N=len(X); h=N//2; bound=math.sqrt(2*math.log(6))+math.sqrt(d)/k
    rng=random.Random(1201+d*10+k); checked=0; maxlen=0.; matches=set(); allcuts=set()
    colors=product(range(3),repeat=N) if exhaustive else (tuple(rng.randrange(3) for _ in X) for _ in range(samples*2))
    for color in colors:
        groups=[[i for i,a in enumerate(color) if a==c] for c in range(3)]; groups=[g for g in groups if g]
        if len(groups)<2 or max(map(len,groups))>h: continue
        M=match_classes(X,groups,brute=N<=8); matches.add(M); checked+=1
        val=mean_length(X,k,M); maxlen=max(maxlen,val); assert val<=bound+1e-12
        if not exhaustive and checked>=samples: break
    if exhaustive:
        for mask in range(1,(1<<N)-1):
            assert max(crossing(M,mask) for M in matches)==min(mask.bit_count(),N-mask.bit_count()); allcuts.add(mask)
    return dict(d=d,k=k,N=N,valid_colorings_checked=checked,distinct_matchings=len(matches),all_nontrivial_oriented_cuts_checked=len(allcuts),max_mean_length=maxlen,analytic_bound=bound,exhaustive=exhaustive)

def tree_tests(d,k):
    X=grid(d,k); N=len(X); h=N//2; trees=binary_trees(N); checked=0
    for es in trees:
        cuts=tree_cuts(es,N); groups=centroid_groups(N,cuts); M=match_classes(X,groups,brute=N<=8)
        for mask in cuts: assert crossing(M,mask)==min(mask.bit_count(),N-mask.bit_count())
        checked+=len(cuts)
    expected=math.prod(range(1,2*N-4,2)); assert len(trees)==expected==len(set(trees))
    return dict(N=N,maximal_compatible_trees=len(trees),cut_saturation_assertions=checked)

def stage_coord(i,k,t):
    if t%2==0: return i^1
    if i in (0,k-1): return i
    return i+1 if i%2 else i-1

def routing(d,k):
    X=grid(d,k); N=len(X); ix={x:i for i,x in enumerate(X)}; anti=[ix[tuple(k-1-a for a in x)] for x in X]
    src=[i for i in range(N) if i<anti[i]]; pos=src[:]; maxcong=0
    for t in range(k):
        perm=[ix[tuple(stage_coord(a,k,t) for a in x)] for x in X]
        assert sorted(perm)==list(range(N)) and all(perm[perm[i]]==i for i in range(N))
        M={edge(i,j) for i,j in enumerate(perm) if i!=j}; fixed=[i for i,j in enumerate(perm) if i==j]
        if fixed:
            for i in fixed:
                x=X[i]; j=ix[(k-1-x[0],*x[1:])]; assert j in fixed; M.add(edge(i,j))
        assert len(M)==N//2 and sorted(x for e in M for x in e)==list(range(N))
        assert all(sqdist(X[i],X[j])<=max(d,(k-1)**2) for i,j in M)
        nxt=[perm[i] for i in pos]; counts=Counter(edge(i,j) for i,j in zip(pos,nxt) if i!=j)
        assert len(set(nxt))==len(src) and all(e in M for e in counts)
        assert max(counts.values(),default=0)<=2; maxcong=max(maxcong,max(counts.values(),default=0)); pos=nxt
    assert pos==[anti[i] for i in src]
    return dict(d=d,k=k,N=N,paths=len(src),stages=k,max_congestion=maxcong,exact_copy_upper_bound=2*k)

def three_group_counts():
    # Independent exhaustive integer check of the three-party routing lemma.
    triples=list(product(range(6),repeat=3)); tested=0
    for s in triples:
        for t in triples:
            if any(s[i]+s[j]<t[i]+t[j] for i,j in combinations(range(3),2)): continue
            deficient=[i for i in range(3) if s[i]<t[i]]; assert len(deficient)<=1
            if deficient:
                i=deficient[0]; deficit=t[i]-s[i]; assert all(s[j]-t[j]>=deficit for j in range(3) if j!=i)
            tested+=1
    return tested

def main():
    out={"status":"PASS","scope":"Finite exact combinatorial tests; geometric length bounds use floating point only; EP is not checked.",
         "colorings":[color_tests(2,2,True),color_tests(3,2,True),color_tests(2,4,False),color_tests(3,4,False)],
         "trees":[tree_tests(2,2),tree_tests(3,2)],
         "routing":[routing(2,2),routing(3,2),routing(2,4),routing(3,4),routing(4,6)],
         "three_group_degree_cases":three_group_counts()}
    p=ROOT/'verification'/'summary.json'; p.parent.mkdir(exist_ok=True); p.write_text(json.dumps(out,indent=2)+'\n'); print(json.dumps(out,indent=2))
if __name__=='__main__': main()
