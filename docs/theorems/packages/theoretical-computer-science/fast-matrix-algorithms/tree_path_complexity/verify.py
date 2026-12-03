#!/usr/bin/env python3
"""Finite exact regression checks for the signature and covariance reductions.

Uses ordinary integer/Fraction matrix arithmetic, not the imported fast algorithms.
Python dicts intern exact trie nodes (hash collisions do not affect correctness);
the paper uses balanced search trees to guarantee worst-case preprocessing time.
"""
from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations
from random import Random

class Trie:
    def __init__(self, q):
        self.h = max(1, q.bit_length())
        # node 0 is empty at any height, node 1 is an occupied leaf
        self.nodes = [None, None]
        self.intern = {}
        self.toggles = 0

    def node(self, h, l, r):
        if l == r == 0:
            return 0
        key = (h, l, r)
        if key not in self.intern:
            self.intern[key] = len(self.nodes)
            self.nodes.append(key)
        return self.intern[key]

    def toggle(self, root, i):
        self.toggles += 1
        def rec(x, h):
            if h == 0:
                return 1 - x
            l, r = self.nodes[x][1:] if x else (0, 0)
            if (i >> (h - 1)) & 1:
                r = rec(r, h - 1)
            else:
                l = rec(l, h - 1)
            return self.node(h, l, r)
        return rec(root, self.h)

    def elements(self, root):
        def rec(x, h, pref):
            if not x:
                return
            if h == 0:
                yield pref
            else:
                _, l, r = self.nodes[x]
                yield from rec(l, h-1, pref)
                yield from rec(r, h-1, pref | (1 << (h-1)))
        return rec(root, self.h, 0)


def root_tree(n, edges):
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i)); adj[v].append((u, i))
    parent = [-1]*n; pedge = [-1]*n; depth = [0]*n
    order = [0]; parent[0] = 0
    for u in order:
        for v, i in adj[u]:
            if parent[v] == -1:
                parent[v] = u; pedge[v] = i; depth[v] = depth[u]+1
                order.append(v)
    assert len(order) == n and len(edges) == n-1
    return adj, parent, pedge, depth, order


def group(n, edges, queries):
    adj, parent, pedge, depth, order = root_tree(n, edges)
    q = len(queries); tr = Trie(q)
    at = [[] for _ in range(n)]
    for i, (u,v) in enumerate(queries):
        assert u != v
        at[u].append(i); at[v].append(i)
    count = [0]*n; roots = [0]*n
    for u in reversed(order):
        children = [v for v,_ in adj[u] if v != parent[u]]
        count[u] = len(at[u]) + sum(count[v] for v in children)
        big = max(children, key=count.__getitem__, default=None)
        root = roots[big] if big is not None else 0
        for v in children:
            if v != big:
                for i in tr.elements(roots[v]):
                    root = tr.toggle(root, i)
        for i in at[u]:
            root = tr.toggle(root, i)
        roots[u] = root
    assert roots[0] == 0
    assert tr.toggles <= 2*q*(1+(2*q).bit_length())
    gs = defaultdict(list)
    for v in order[1:]:
        if roots[v]:
            gs[roots[v]].append(pedge[v])
    return {tuple(tr.elements(k)): sorted(es) for k,es in gs.items()}, (parent,pedge,depth,order)


def naive_paths(n, edges, queries):
    # Independent BFS for each query; not using root_tree's ancestry.
    adj = [[] for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        adj[u].append((v,i)); adj[v].append((u,i))
    paths=[]
    for u,v in queries:
        prev={u:(None,None)}; todo=deque([u])
        while todo:
            a=todo.popleft()
            if a==v: break
            for b,e in adj[a]:
                if b not in prev:
                    prev[b]=(a,e); todo.append(b)
        path=[]; a=v
        while a!=u:
            a,e=prev[a]; path.append(e)
        paths.append(path)
    return paths


def groups_from_paths(N, paths):
    sig=[[] for _ in range(N)]
    for i, path in enumerate(paths):
        for e in path: sig[e].append(i)
    out=defaultdict(list)
    for e,s in enumerate(sig):
        if s: out[tuple(s)].append(e)
    return dict(out)


def rank(cols, q, prime=None):
    rows=[[int(i in s) for s in cols] for i in range(q)]
    if not prime: rows=[[Q(x) for x in row] for row in rows]
    j=0
    for k in range(len(cols)):
        hit=next((i for i in range(j,q) if rows[i][k]),None)
        if hit is None: continue
        rows[j],rows[hit]=rows[hit],rows[j]
        pivot=rows[j][k]
        inv=pow(pivot,-1,prime) if prime else 1/pivot
        rows[j]=[(x*inv)%prime if prime else x*inv for x in rows[j]]
        for i in range(j+1,q):
            a=rows[i][k]
            if a: rows[i]=[(x-a*y)%prime if prime else x-a*y for x,y in zip(rows[i],rows[j])]
        j+=1
        if j==q: break
    return j


def bound(r, line=False):
    if not r: return 0
    if line: return 2*r-1
    return 1 if r==1 else 3*r-3


def vec_add(x,y): return tuple(a+b for a,b in zip(x,y))
def vec_sub(x,y): return tuple(a-b for a,b in zip(x,y))
def vec_mul(c,x): return tuple(c*a for a in x)
def outer(x,y): return tuple(a*b for a in x for b in y)

def naive_stat(paths,x,y,p,d):
    out=[]; centered=[]
    for path in paths:
        m=tuple(sum(x[e][a]*y[e][b] for e in path) for a in range(p) for b in range(d))
        sx=tuple(sum(x[e][a] for e in path) for a in range(p))
        sy=tuple(sum(y[e][b] for e in path) for b in range(d))
        out.append(m); centered.append(vec_sub(m,vec_mul(Q(1,len(path)),outer(sx,sy))))
    return out,centered


def grouped_stat(n,edges,queries,x,y,p,d):
    gs,(parent,pedge,depth,order)=group(n,edges,queries)
    labels={}; blocks={}
    for s,es in gs.items():
        B=tuple(sum(x[e][a]*y[e][b] for e in es) for a in range(p) for b in range(d))
        sx=tuple(sum(x[e][a] for e in es) for a in range(p))
        sy=tuple(sum(y[e][b] for e in es) for b in range(d))
        labels[es[0]]=B+sx+sy+(len(es),); blocks[s]=B
    pref=[None]*n; pref[0]=(0,)*(p*d+p+d+1)
    for v in order[1:]:
        pref[v]=vec_add(pref[parent[v]],labels[pedge[v]]) if pedge[v] in labels else pref[parent[v]]
    res=[]; centered=[]
    for u,v in queries:
        a,b=u,v
        while depth[a]>depth[b]: a=parent[a]
        while depth[b]>depth[a]: b=parent[b]
        while a!=b: a,b=parent[a],parent[b]
        z=vec_sub(vec_add(pref[u],pref[v]),vec_mul(2,pref[a]))
        m=z[:p*d]; sx=z[p*d:p*d+p]; sy=z[p*d+p:-1]
        res.append(m); centered.append(vec_sub(m,vec_mul(Q(1,z[-1]),outer(sx,sy))))
    return res,centered,blocks


def recover(cols, q, values):
    # Exact elimination of the incidence output map, independently for each scalar coordinate.
    k=len(cols); width=len(values[0]); a=[[Q(int(i in s)) for s in cols]+[Q(v) for v in values[i]] for i in range(q)]
    for j in range(k):
        i=next(i for i in range(j,q) if a[i][j]); a[i],a[j]=a[j],a[i]
        z=a[j][j]; a[j]=[v/z for v in a[j]]
        for i in range(q):
            if i!=j:
                z=a[i][j]; a[i]=[v-z*w for v,w in zip(a[i],a[j])]
    return [tuple(row[k:k+width]) for row in a[:k]]


def double_caterpillar(r):
    edges=[]; next_id=2*r
    def build(seq):
        nonlocal next_id
        root=seq[0]
        for leaf in seq[1:]:
            z=next_id; next_id+=1
            edges.extend([(z,root),(z,leaf)]); root=z
        return root
    a=build(list(range(r))); b=build(list(range(2*r-1,r-1,-1)))
    edges.append((a,b)); return next_id,edges,[(i,r+i) for i in range(r)]


def omega(a,b,c):
    x,y,z=sorted(map(Q,(a,b,c)),reverse=True)
    return x+y+(max(0,(x+y)*z-x*y)**2/(4*x*y*z) if z else 0)


def main():
    rng=Random(20261202); instances=0; subset_checks=0; extraction_checks=0; stat_checks=0
    for it in range(180):
        n=rng.randint(2,13); q=rng.randint(1,7); line=(it%3==0)
        edges=[(i-1 if line else rng.randrange(i),i) for i in range(1,n)]
        queries=[tuple(rng.sample(range(n),2)) for _ in range(q)]
        paths=naive_paths(n,edges,queries)
        gs,_=group(n,edges,queries)
        assert gs==groups_from_paths(n-1,paths)
        instances+=1
        sig=list(gs)
        # All subsets for small workloads, plus random subsets for larger ones.
        subs=(list(combinations(sig,k) for k in range(len(sig)+1)) if len(sig)<=7 else None)
        sample=[a for batch in subs for a in batch] if subs is not None else [tuple(rng.sample(sig,rng.randrange(len(sig)+1))) for _ in range(40)]+[tuple(sig)]
        for cols in sample:
            for prime in (2,3,5,None):
                rr=rank(cols,q,prime)
                assert len(cols)<=bound(rr,line),(cols,rr,prime,line)
                subset_checks+=1
        p,d=rng.randint(1,4),rng.randint(1,4)
        x=[tuple(rng.randint(-4,4) for _ in range(p)) for _ in edges]
        y=[tuple(rng.randint(-4,4) for _ in range(d)) for _ in edges]
        res,cent,blocks=grouped_stat(n,edges,queries,x,y,p,d)
        expected,expected_c=naive_stat(paths,x,y,p,d)
        assert res==expected and cent==expected_c
        w=[tuple(rng.randint(-4,4) for _ in range(p*d)) for _ in queries]
        assert sum(a*b for v,t in zip(res,w) for a,b in zip(v,t))==sum(a*b for v,t in zip(expected,w) for a,b in zip(v,t))
        stat_checks+=1
        # Select a maximal independent family and test the exact linear recovery.
        I=[]
        for s in sig:
            if rank(I+[s],q)>len(I): I.append(s)
        allowed={e for s in I for e in gs[s]}
        xx=[v if e in allowed else (0,)*p for e,v in enumerate(x)]
        val,_=naive_stat(paths,xx,y,p,d)
        assert recover(I,q,val)==[blocks[s] for s in I]
        extraction_checks+=1
    for r in range(3,21):
        n,e,queries=double_caterpillar(r)
        g,_=group(n,e,queries)
        assert len(g)==3*r-3
        for f in (None,2,3,5): assert rank(list(g),r,f)==r
    for r in range(2,21):
        n=2*r; e=[(i,i+1) for i in range(n-1)]; qs=[(i,r+i) for i in range(r)]
        g,_=group(n,e,qs); assert len(g)==2*r-1
        for f in (None,2,3,5): assert rank(list(g),r,f)==r
    # Centering lower-bound gadget: two opposite copies, independent exact data.
    center_checks=0
    for k in range(1,15):
        p,d=3,4
        x=[tuple(rng.randint(-9,9) for _ in range(p)) for _ in range(k)]
        y=[tuple(rng.randint(-9,9) for _ in range(d)) for _ in range(k)]
        xx=[z for v in x for z in (v,vec_mul(-1,v))]; yy=[z for v in y for z in (v,vec_mul(-1,v))]
        raw,_=naive_stat([list(range(k))],x,y,p,d)
        _,center=naive_stat([list(range(2*k))],xx,yy,p,d)
        assert center[0]==vec_mul(2,raw[0]); center_checks+=1
    finite_h=0
    for N in range(1,35):
        for q in range(1,2*N+1):
            for L in range(1,N+1):
                h=min(L,max(1,(N+q-1)//q)); assert min(N,q*L)<=q*h
                if q<=N: assert 2*min(L,N//q)>=h
                if L>=2 and q<=N//2: assert 4*min(L//2,N//(2*q))>=h
                finite_h+=1
    phase_checks=0
    for a in range(1,13):
        for g in range(0,36):
            aa,gg=Q(a,4),Q(g,8)
            expected=2*aa if gg<=aa/2 else aa+gg+aa**2/(4*gg)
            assert omega(aa,gg,aa)==expected
            phase_checks+=1
    assert omega(1,2,1)==Q(25,8) and 1+omega(1,1,1)==Q(13,4)
    print('PASS: exact seeded finite checks')
    print(f'Signature grouping vs independent BFS: {instances}')
    print(f'Hereditary rank-density tests (Q, F2, F3, F5): {subset_checks}')
    print(f'Matrix/centered/scalar workload comparisons: {stat_checks}')
    print(f'Independent-family output recovery tests: {extraction_checks}')
    print('Sharp caterpillars r=3..20 and intervals r=2..20, four fields: passed')
    print(f'Centered signed-pair restrictions: {center_checks}')
    print(f'Integer cutoff and rounding inequalities: {finite_h}')
    print(f'Exact rational phase-law substitutions: {phase_checks}')
    print('These checks do not establish historical novelty or verify imported rank theorems.')

if __name__=='__main__': main()
