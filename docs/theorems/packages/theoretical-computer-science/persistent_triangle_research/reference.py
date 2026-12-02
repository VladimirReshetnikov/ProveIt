"""Exact reference for the dyadic compiler; no third-party dependencies.
The static oracle uses ordinary integer arithmetic, not the asymptotic MM kernel.
Rows of both operands are stored as (outer, middle) -> integer.
"""
from collections import defaultdict


def cover(l, r, p):
    """Disjoint heap nodes covering [l,r), leaves p..2p-1."""
    assert 0 <= l <= r <= p and p > 0 and p & (p-1) == 0
    l += p; r += p
    out = []
    while l < r:
        if l & 1:
            out.append(l); l += 1
        if r & 1:
            r -= 1; out.append(r)
        l //= 2; r //= 2
    return out


def ancestors(t, p):
    assert 0 <= t < p
    out = []
    v = p+t
    while v:
        out.append(v); v //= 2
    return out


def pad(n):
    assert n >= 1
    return 1 << (n-1).bit_length()


def compact(d):
    return {k:v for k,v in d.items() if v}


def compile_intervals(records, length):
    p = pad(length)
    out = defaultdict(int)
    for i,k,l,r,w in records:
        assert 0 <= l <= r <= length
        for s in cover(l,r,p):
            out[((i,s),k)] += w
    return compact(out),p


def compile_events(events, length):
    p = pad(length)
    out = defaultdict(int)
    for i,k,t,w in events:
        assert 0 <= t < length
        for s in ancestors(t,p):
            out[((i,s),k)] += w
    return compact(out),p


def rows(M):
    out = defaultdict(dict)
    for (i,k),x in M.items():
        if x: out[i][k] = x
    return out


def masked_naive(A,B,W):
    ar,br = rows(A),rows(B)
    return {(i,j):sum(x*br.get(j,{}).get(k,0) for k,x in ar.get(i,{}).items())
            for i,j in W}


def masked_heavy_light(A,B,W,d):
    """Reference implementation of static heavy/light proof; naive dense MM."""
    assert d >= 1
    W = set(W)
    ar,br = rows(A),rows(B)
    hi = [i for i,x in ar.items() if len(x)>d]
    hj = [j for j,x in br.items() if len(x)>d]
    si,sj = set(hi),set(hj)
    out = dict.fromkeys(W,0)
    hq = set()
    for i,j in W:
        x,y=ar.get(i,{}),br.get(j,{})
        if i not in si or j not in sj:
            if len(x)>len(y): x,y=y,x
            out[i,j]=sum(v*y.get(k,0) for k,v in x.items())
        else: hq.add((i,j))
    ac,bc = defaultdict(dict),defaultdict(dict)
    for i in hi:
        for k,x in ar[i].items(): ac[k][i]=x
    for j in hj:
        for k,x in br[j].items(): bc[k][j]=x
    hk=[]
    for k in set(ac)|set(bc):
        x,y=ac[k],bc[k]
        if len(x)+len(y)>d: hk.append(k)
        else:
            for i,a in x.items():
                for j,b in y.items():
                    if (i,j) in hq: out[i,j]+=a*b
    # Full dense product (reference cubic kernel), only selected entries retained.
    for i in hi:
        for j in hj:
            v=sum(ar[i].get(k,0)*br[j].get(k,0) for k in hk)
            if (i,j) in hq: out[i,j]+=v
    return out


def masked_bitplanes(A,B,W):
    """Signed binary-plane reduction to unweighted tripartite triangle queries."""
    W=set(W)
    L=max([abs(x).bit_length() for x in list(A.values())+list(B.values())]+[0])
    out=dict.fromkeys(W,0)
    for b in range(L):
        for c in range(L):
            for s in [-1,1]:
                X={k:1 for k,v in A.items() if s*v>0 and (abs(v)>>b)&1}
                for t in [-1,1]:
                    Y={k:1 for k,v in B.items() if t*v>0 and (abs(v)>>c)&1}
                    D=masked_naive(X,Y,W)
                    for k,v in D.items(): out[k]+=s*t*(1<<(b+c))*v
    return out


def evaluate(A,B,expansions,oracle=masked_naive):
    W={pair for group in expansions for pair in group}
    P=oracle(A,B,W)
    return [sum(P[pair] for pair in group) for group in expansions]


def interval_queries(A,na,B,nb,queries,oracle=masked_naive):
    X,pa=compile_intervals(A,na); Y,pb=compile_intervals(B,nb)
    exp=[ [((i,s),(j,t)) for s in ancestors(u,pa) for t in ancestors(v,pb)]
           for i,j,u,v in queries ]
    return evaluate(X,Y,exp,oracle)


def window_queries(A,na,B,nb,queries,oracle=masked_naive):
    X,pa=compile_events(A,na); Y,pb=compile_events(B,nb)
    exp=[]
    for i,j,l,r,a,b in queries:
        assert 0<=l<=r<=na and 0<=a<=b<=nb
        exp.append([((i,s),(j,t)) for s in cover(l,r,pa) for t in cover(a,b,pb)])
    return evaluate(X,Y,exp,oracle)


def assignment_intervals(parents, changes):
    """One root at 0; parents[u]<u for u>0. Root changes set initial values.
    changes[u] is an ordered list of (outer,middle,new_value).
    Returns additive interval records and Euler entry times.
    """
    n=len(parents); assert n and parents[0]==-1 and len(changes)==n
    kids=[[] for _ in parents]
    for u in range(1,n):
        assert 0<=parents[u]<u
        kids[parents[u]].append(u)
    tin=[0]*n; tout=[0]*n; stack=[(0,False)]; time=0
    while stack:
        u,exit=stack.pop()
        if exit: tout[u]=time
        else:
            tin[u]=time; time+=1
            stack.append((u,True)); stack.extend((v,False) for v in reversed(kids[u]))
    cur={}; undo=[[] for _ in parents]; records=[]; stack=[(0,False)]
    while stack:
        u,exit=stack.pop()
        if exit:
            for key,old in reversed(undo[u]):
                if old: cur[key]=old
                else: cur.pop(key,None)
            continue
        for i,k,new in changes[u]:
            key=(i,k); old=cur.get(key,0); delta=new-old
            undo[u].append((key,old))
            if delta: records.append((i,k,tin[u],tout[u],delta))
            if new: cur[key]=new
            else: cur.pop(key,None)
        stack.append((u,True)); stack.extend((v,False) for v in reversed(kids[u]))
    return records,tin


def version_queries(pa,ca,pb,cb,queries,oracle=masked_naive):
    A,ta=assignment_intervals(pa,ca); B,tb=assignment_intervals(pb,cb)
    return interval_queries(A,len(pa),B,len(pb),[(i,j,ta[u],tb[v]) for i,j,u,v in queries],oracle)


def triangle_trace(initial, updates, oracle=masked_naive):
    """Weighted simple undirected graph; return initial and every updated total.
    initial is dict {(u,v):weight}, u<v; updates list (u,v,new_weight), u<v.
    Zero means absent, weights may be negative. No loops.
    """
    assert all(u<v for u,v in initial) and all(u<v for u,v,_ in updates)
    parents=[-1]+list(range(len(updates)))
    root=[(a,b,w) for (u,v),w in initial.items() if w for a,b in [(u,v),(v,u)]]
    changes=[root]+[[(u,v,w),(v,u,w)] for u,v,w in updates]
    initial_keys=[k for k,w in initial.items() if w]
    queries=[(u,v,0,0) for u,v in initial_keys]+[(u,v,t,t) for t,(u,v,w) in enumerate(updates)]
    dots=version_queries(parents,changes,parents,changes,queries,oracle)
    tot=sum(initial[k]*s for k,s in zip(initial_keys,dots))
    assert tot%3==0
    tot//=3; out=[tot]; cur=dict(initial)
    for (u,v,w),d in zip(updates,dots[len(initial_keys):]):
        tot+=(w-cur.get((u,v),0))*d; out.append(tot); cur[u,v]=w
    return out
