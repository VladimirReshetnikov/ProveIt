#!/usr/bin/env python3
"""Exact finite checks for the projection and laminar-observation theorems.
Not an implementation of the imported FPRAS or polynomial-time SFM/LP.
All enumerations are intentionally exponential and restricted to tiny instances.
"""
from itertools import product, combinations
from collections import Counter
from random import Random

RNG = Random(20261202)

def masks(n):
    return range(1 << n)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def sums(x, S):
    return sum(v for i,v in enumerate(x) if S>>i&1)

def imbalance(n, edges, x):
    d=[0]*n
    for (a,b), v in zip(edges,x):
        d[a]-=v; d[b]+=v
    return tuple(d)

def box(bounds):
    return product(*(range(l,u+1) for l,u in bounds))

def q_rank(n, edges, bounds):
    return [sum(u if (S>>b&1) and not (S>>a&1) else
                -l if (S>>a&1) and not (S>>b&1) else 0
                for (a,b),(l,u) in zip(edges,bounds)) for S in masks(n)]

def base(x,g):
    return sum(x)==g[-1] and all(sums(x,S)<=g[S] for S in range(len(g)))

def submod(g):
    return g[0]==0 and all(g[S]+g[T]>=g[S&T]+g[S|T]
                           for S in range(len(g)) for T in range(len(g)))

def feasible(n,edges,bounds,g):
    return {x for x in box(bounds) if base(imbalance(n,edges,x),g)}

def project(n,edges,bounds,g,visible):
    visible=tuple(sorted(visible)); hidden=[i for i in range(len(edges)) if i not in visible]
    select=lambda seq,ids:[seq[i] for i in ids]
    q=q_rank(n,select(edges,hidden),select(bounds,hidden))
    allmask=(1<<n)-1
    gp=[g[S]+q[allmask^S] for S in masks(n)]
    assert submod(gp) and gp[-1]==0
    rhs=feasible(n,select(edges,visible),select(bounds,visible),gp)
    lhs={tuple(x[i] for i in visible) for x in feasible(n,edges,bounds,g)}
    assert lhs==rhs, (n,edges,bounds,g,visible,lhs,rhs)
    return len(lhs)

def port_check(n,edges,bounds,g):
    c=[u-l for l,u in bounds]; R=sum(c)
    dl=imbalance(n,edges,[l for l,u in bounds]); b=[0]*n
    for (t,h),v in zip(edges,c): b[t]+=v
    H=[g[S]-sums(dl,S)+sums(b,S) for S in masks(n)]
    assert submod(H) and H[-1]==R
    lhs=feasible(n,edges,bounds,g)
    if min(H)<0:
        assert not lhs; return
    s=[min(H[T] for T in masks(n) if T&S==S) for S in masks(n)]
    assert submod(s) and s[0]==0 and s[-1]==R
    support=0
    for t,h in edges: support|=1<<t|1<<h
    if s[support]<R:
        assert not lhs; return
    got=set()
    for y in box([(0,v) for v in c]):
        z=[0]*n
        for (t,h),v,w in zip(edges,c,y): z[t]+=v-w; z[h]+=w
        if base(z,s): got.add(tuple(l+w for (l,u),w in zip(bounds,y)))
    assert got==lhs

def face_rank(n,g,p):
    blocks=[sum(1<<v for v in range(n) if p[v]==a) for a in sorted(set(p))]
    out=[]
    for T in masks(n):
        S=0; val=0
        for C in blocks:
            val+=g[S|(T&C)]-g[S]; S|=C
        out.append(val)
    return out

def random_cases():
    pchecks=0; total=0; empty=0
    for rep in range(300):
        n=RNG.randint(1,5); m=RNG.randint(0,6)
        edges=[(RNG.randrange(n),RNG.randrange(n)) for _ in range(m)]
        bounds=[]
        for i in range(m):
            l=RNG.randint(-2,1); bounds.append((l,l+RNG.randint(0,3)))
        # Mix modular plus arbitrary signed cut ranks, and shifted uniform matroid ranks.
        if rep%2==0:
            aux=[(RNG.randrange(n),RNG.randrange(n)) for _ in range(RNG.randint(0,5))]
            ab=[(0,RNG.randint(0,2)) for _ in aux]; q=q_rank(n,aux,ab)
            shift=[RNG.randint(-2,2) for _ in range(n-1)]; shift.append(-sum(shift))
            g=[q[S]+sums(shift,S) for S in masks(n)]
        else:
            k=RNG.randrange(n+1); shift=[RNG.randint(-1,2) for _ in range(n-1)]; shift.append(k-sum(shift))
            g=[min(k,S.bit_count())-sums(shift,S) for S in masks(n)]
        assert submod(g) and g[-1]==0
        if not feasible(n,edges,bounds,g): empty+=1
        for visible in [[],list(range(m)),[i for i in range(m) if RNG.getrandbits(1)]]:
            project(n,edges,bounds,g,visible); total+=1
        port_check(n,edges,bounds,g); pchecks+=1
    return total,pchecks,empty

def optimal_cases():
    count=0; nontrivial=0
    for rep in range(180):
        n=RNG.randint(2,5); m=RNG.randint(1,6)
        edges=[(RNG.randrange(n),RNG.randrange(n)) for _ in range(m)]
        bounds=[]; f0=[]; intervals=[]
        for i in range(m):
            l=RNG.randint(-2,0); u=l+RNG.randint(0,3); k=RNG.randint(l,u)
            bounds.append((l,u)); f0.append(k); intervals.append((RNG.randint(l,k),RNG.randint(k,u)))
        p=[RNG.randint(-2,2) for _ in range(n)]
        aux=[]
        for _ in range(4):
            t,h=RNG.randrange(n),RNG.randrange(n)
            if p[h]<p[t]: t,h=h,t
            aux.append((t,h))
        q=q_rank(n,aux,[(0,RNG.randint(0,2)) for _ in aux]); shift=imbalance(n,edges,f0)
        g=[q[S]+sums(shift,S) for S in masks(n)]
        gp=face_rank(n,g,p)
        assert submod(gp) and gp[-1]==0
        def cost(x):
            return sum((p[h]-p[t])*k+max(0,l-k,k-u)**2
                       for (t,h),k,(l,u) in zip(edges,x,intervals))
        fam=feasible(n,edges,bounds,g)
        assert tuple(f0) in fam
        M=min(map(cost,fam)); opt={x for x in fam if cost(x)==M}
        claimed=feasible(n,edges,intervals,gp)
        assert opt==claimed
        if opt!=fam: nontrivial+=1
        visible=[i for i in range(m) if RNG.getrandbits(1)]
        project(n,edges,intervals,gp,visible); count+=1
    return count,nontrivial

def laminar_tree_lift(n,edges,bounds,families,balances):
    """Compile specified endpoint families and balance observations, as in Section 7.
    Returns the extended graph, safe bounds, rank label representatives, and
    linear maps (integer coefficients) for all uniquely determined arc values.
    """
    m=len(edges); new_edges=[list(e) for e in edges]; new_bounds=list(bounds)
    coeffs=[tuple(int(i==j) for i in range(m)) for j in range(m)]
    reps=list(range(n)); nextnode=n; measurements={}
    def node():
        nonlocal nextnode
        v=nextnode; nextnode+=1; return v
    def add(t,h,co,lo,hi):
        idx=len(new_edges); new_edges.append([t,h]); new_bounds.append((lo,hi)); coeffs.append(tuple(co)); return idx
    for v in balances:
        vv=node(); reps[v]=vv
        co=[int(h==v)-int(t==v) for t,h in edges]
        lo=sum(min(c*l,c*u) for c,(l,u) in zip(co,bounds)); hi=sum(max(c*l,c*u) for c,(l,u) in zip(co,bounds))
        measurements[('balance',v)]=add(v,vv,co,lo,hi)
    for (v,side),groups in families.items():
        I=frozenset(i for i,e in enumerate(edges) if e[side]==v)
        if not I: continue
        groups=set(map(frozenset,groups)); assert all(S<=I for S in groups)
        sets={S for S in groups if S}|{frozenset([i]) for i in I}|{I}
        assert all(not(S&T) or S<=T or T<=S for S in sets for T in sets)
        nodes={S:node() for S in sorted(sets,key=lambda S:(len(S),sorted(S)))}
        for S in sets:
            parent=v if S==I else nodes[min((T for T in sets if S<T),key=len)]
            a,b=(parent,nodes[S]) if side==0 else (nodes[S],parent)
            idx=add(a,b,[int(i in S) for i in range(m)],sum(bounds[i][0] for i in S),sum(bounds[i][1] for i in S))
            if S in groups: measurements[('group',v,side,S)]=idx
        for i in I: new_edges[i][side]=nodes[frozenset([i])]
    return nextnode,[tuple(e) for e in new_edges],new_bounds,reps,coeffs,measurements

def laminar_check():
    # Parallel and loop arcs, both endpoint trees, nested and crossing across endpoints.
    n=3; edges=[(0,1),(0,1),(0,1),(0,0),(1,2)]
    bounds=[(-1,1),(0,1),(0,1),(0,1),(0,1)]
    groups={(0,0):[{0,1},{0,1,2,3}],(1,1):[{1,2},{0,1,2}],(0,1):[{3}],(1,0):[{4}]}
    N,E,B,reps,coef,meas=laminar_tree_lift(n,edges,bounds,groups,[0,2])
    cnt=0; sigs=set()
    for f in box(bounds):
        x=tuple(dot(c,f) for c in coef)
        assert all(l<=k<=u for k,(l,u) in zip(x,B))
        dy=imbalance(N,E,x); old=imbalance(n,edges,f)
        assert tuple(dy[r] for r in reps)==old
        assert all(dy[v]==0 for v in range(N) if v not in reps)
        sigs.add(tuple(x[i] for i in meas.values())); cnt+=1
        # Independently recover the unique lift with conservation, by the tree recursion:
        for key,idx in meas.items():
            if key[0]=='balance': assert x[idx]==old[key[1]]
            else: assert x[idx]==sum(f[i] for i in key[3])
    # Small separate example: exhaustively enumerate extended graph to test unique lift.
    n=2; edges=[(0,1),(0,1)]; bounds=[(0,1),(0,1)]
    N,E,B,reps,coef,meas=laminar_tree_lift(n,edges,bounds,{(0,0):[{0,1}],(1,1):[{0,1}]},[1])
    all_lifts={tuple(dot(c,f) for c in coef) for f in box(bounds)}
    got={x for x in box(B) if all(imbalance(N,E,x)[v]==0 for v in range(N) if v not in reps)}
    assert got==all_lifts
    return cnt,len(sigs),len(got)

def boundary():
    T=[(1,1,1),(1,2,2),(2,1,2),(2,2,1)]
    pairs={tuple(ij):0 for ij in combinations(range(3),2)}; triple=0
    for J in combinations(T,2):
        good=[len({t[i] for t in J})==2 for i in range(3)]
        for ij in pairs: pairs[ij]+=all(good[i] for i in ij)
        triple+=all(good)
    assert all(pairs.values()) and triple==0
    return pairs,triple

def unequal_fibers():
    N=10
    fibers=Counter(x[0] for x in product(range(N+1),repeat=3) if sum(x)==N)
    assert dict(fibers)=={i:N-i+1 for i in range(N+1)}
    return len(fibers),sum(fibers.values()),max(fibers.values())//min(fibers.values())

if __name__=='__main__':
    print('Seed: 20261202')
    p,pc,emp=random_cases(); print(f'Projection comparisons: {p}; port checks: {pc}; empty base instances: {emp}')
    o,non=optimal_cases(); print(f'Convex optimum / projection comparisons: {o}; strict optimal subsets: {non}')
    a,b,c=laminar_check(); print(f'Joint laminar lift checks: {a}; distinct signatures: {b}; exhaustive unique-lift small example: {c}')
    print('Pairwise-feasible obstruction:',boundary())
    print('Unequal fibers (visible, full, ratio):',unequal_fibers())
    print('All finite checks passed.')
