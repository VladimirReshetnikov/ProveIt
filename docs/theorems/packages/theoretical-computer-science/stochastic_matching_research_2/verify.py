#!/usr/bin/env python3
"""Exact finite regression checks; standard library only. Not a formal proof."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import prod
from collections import deque


def subsets(seq):
    seq = tuple(seq)
    for k in range(len(seq)+1):
        yield from combinations(seq,k)


def edge(u,v):
    return tuple(sorted((u,v)))


def adjacency(n, edges):
    adj=[[] for _ in range(n)]
    for u,v in edges:
        adj[u].append(v); adj[v].append(u)
    return adj


def matching(n, edges):
    """Maximum matching of a bipartite graph by augmenting paths."""
    adj=adjacency(n,edges); color=[-1]*n
    for u in range(n):
        if color[u]>=0: continue
        color[u]=0; queue=deque([u])
        while queue:
            v=queue.popleft()
            for w in adj[v]:
                if color[w]<0:
                    color[w]=1-color[v]; queue.append(w)
                else: assert color[w]!=color[v]
    match={}
    def aug(v,seen):
        for w in adj[v]:
            if w in seen: continue
            seen.add(w)
            if w not in match or aug(match[w],seen):
                match[w]=v; return True
        return False
    return sum(aug(v,set()) for v in range(n) if color[v]==0)


def split(n, edges):
    """Returns vertex count, deterministic gadget edges, and old-edge ports."""
    adj=adjacency(n,edges); ports={}; internal=[]; new_n=0
    for v,ns in enumerate(adj):
        assert ns
        for i,w in enumerate(ns): ports[v,w]=new_n+2*i
        internal += [(new_n+j,new_n+j+1) for j in range(2*len(ns)-2)]
        new_n+=2*len(ns)-1
    rep={e:edge(ports[e[0],e[1]],ports[e[1],e[0]]) for e in edges}
    return new_n,tuple(internal),rep


def subdivide(n, edges, length, pendant=None):
    assert length%2==1
    rep={}; internal=[]; new_n=n
    for e in edges:
        u,v=e
        if pendant and e==pendant[0]: u,v=pendant[1],sum(e)-pendant[1]
        path=[u]+list(range(new_n,new_n+length-1))+[v]
        new_n+=length-1
        pieces=[edge(x,y) for x,y in zip(path,path[1:])]
        rep[e]=pieces[0]; internal+=pieces[1:]
    return new_n,tuple(internal),rep


def full_host(n, length):
    data=tuple((i,n+j) for i in range(n) for j in range(n))
    u,z=2*n,2*n+1
    universal=tuple(edge(u,n+j) for j in range(n)); q=edge(u,z)
    old=data+universal+(q,)
    vj,internal,srep=split(2*n+2,old)
    split_edges=internal+tuple(srep.values())
    leaf=next(v for v,ns in enumerate(adjacency(vj,split_edges)) if len(ns)==1 and v in srep[q])
    vn,si,rrep=subdivide(vj,split_edges,length,(srep[q],leaf))
    final=si+tuple(rrep.values())
    assert len(set(final))==len(final)
    assert max(map(len,adjacency(vn,final)))<=3
    fixed=si+tuple(rrep[e] for e in internal)+tuple(rrep[srep[e]] for e in universal)
    return data,q,old,vj,internal,srep,vn,final,fixed,{e:rrep[srep[e]] for e in data+(q,)}


def check_transfer():
    count=0
    for n in (1,2,3):
        data,q,old,vj,internal,srep,vn,final,fixed,rep=full_host(n,3)
        universal=tuple(e for e in old if e not in data and e!=q)
        baseline=len(internal)//2 + (len(final)//3)
        for S in subsets(data):
            base=matching(2*n,S)
            pair=[]
            for q_on in (False,True):
                old_present=S+universal+((q,) if q_on else ())
                old_value=matching(2*n+2,old_present)
                assert old_value==(base+1 if q_on else min(n,base+1))
                j_realized=internal+tuple(srep[e] for e in old_present)
                assert matching(vj,j_realized)==len(internal)//2+old_value
                h_realized=fixed+tuple(rep[e] for e in S+((q,) if q_on else ()))
                val=matching(vn,h_realized)
                assert val==baseline+old_value
                pair.append(val); count+=1
            assert pair[1]-pair[0]==(base==n)
    return count


def poly_mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c


def check_coefficients():
    count=0
    for n in (1,2,3):
        es=tuple((i,n+j) for i in range(n) for j in range(n))
        for offset in (0,1,2):
            x={e:(i+offset)%5-1 for i,e in enumerate(es)}
            pol=[0]*(n*n+1)
            for S in subsets(es):
                if matching(2*n,S)!=n: continue
                S=set(S); term=[1]
                for e in es: term=poly_mul(term,[0,x[e]] if e in S else [1,-x[e]])
                for i,y in enumerate(term): pol[i]+=y
            expected=sum(prod(x[i,n+pi[i]] for i in range(n)) for pi in permutations(range(n)))
            assert pol[:n]==[0]*n and pol[n]==expected
            count+=1
    return count


def connected(U, T):
    if not U:return False
    adj={u:[] for u in U}
    for u,v in T: adj[u].append(v); adj[v].append(u)
    seen={min(U)}; stack=list(seen)
    while stack:
        for w in adj[stack.pop()]:
            if w not in seen: seen.add(w); stack.append(w)
    return len(seen)==len(U)


def enumerate_sets(n, edges, root, K):
    """Local connected-set growth (same exponential bound via tree walks)."""
    adj=adjacency(n,edges); seen={frozenset({root})}; frontier=list(seen)
    while frontier:
        U=frontier.pop(); yield U
        if len(U)>=K: continue
        for v in U:
            for w in adj[v]:
                if w not in U:
                    new=U|{w}
                    if new not in seen: seen.add(new); frontier.append(new)


def prob_config(E,p,S):
    S=set(S)
    return prod(p[e] if e in S else 1-p[e] for e in E)


def component_terms(n, edges, p, root, K, unique_root):
    for U in enumerate_sets(n,edges,root,K):
        if unique_root and min(U)!=root: continue
        inside=tuple(e for e in edges if set(e)<=U)
        boundary=tuple(e for e in edges if len(set(e)&U)==1)
        absent=prod(1-p[e] for e in boundary)
        for T in subsets(inside):
            if connected(U,T): yield U,T,absent*prob_config(inside,p,T)


def approx_F(n,edges,p,K):
    return sum((matching(n,T)*pr for v in range(n) for U,T,pr in component_terms(n,edges,p,v,K,True)),Q(0))


def approx_D(n,edges,p,pendant,leaf,K):
    root=sum(pendant)-leaf
    E=tuple(e for e in edges if e!=pendant)
    return sum(((matching(n,T+(pendant,))-matching(n,T))*pr for U,T,pr in component_terms(n,E,p,root,K,False)),Q(0))


def check_truncation():
    # A 6-cycle with a two-edge pendant path; and a subdivided claw.
    examples=[(8,tuple(edge(i,(i+1)%6) for i in range(6))+((0,6),(6,7)),(6,7),7),
              (10,((0,1),(1,2),(2,3),(0,4),(4,5),(5,6),(0,7),(7,8),(8,9)),(8,9),9)]
    count=0
    for n,E,q,leaf in examples:
        p={e:Q(i%4+1,7) for i,e in enumerate(E)}
        f=sum((matching(n,S)*prob_config(E,p,S) for S in subsets(E)),Q(0))
        other=tuple(e for e in E if e!=q)
        d=sum(((matching(n,S+(q,))-matching(n,S))*prob_config(other,p,S) for S in subsets(other)),Q(0))
        last_f=last_d=Q(0)
        for K in range(1,n+1):
            af=approx_F(n,E,p,K); ad=approx_D(n,E,p,q,leaf,K)
            assert last_f<=af<=f and last_d<=ad<=d
            last_f,last_d=af,ad; count+=1
        assert last_f==f and last_d==d
    return count


def interpolate_at(xs,ys,z):
    return sum((yi*prod((z-xj)/(xi-xj) for j,xj in enumerate(xs) if i!=j) for i,(xi,yi) in enumerate(zip(xs,ys))),Q(0))


def check_box_interpolation():
    n=4; E=((0,1),(1,2),(2,3)); center=Q(1,2); targets=(Q(0),Q(1),Q(2,3))
    def F(p): return sum((matching(n,S)*prob_config(E,p,S) for S in subsets(E)),Q(0))
    xs=[Q(i,20) for i in range(len(E)+1)]
    pvec=[{e:center+s*(t-center) for e,t in zip(E,targets)} for s in xs]
    assert all(Q(2,5)<v<Q(3,5) for p in pvec for v in p.values())
    assert interpolate_at(xs,[F(p) for p in pvec],Q(1))==F(dict(zip(E,targets)))
    return len(xs)


if __name__=='__main__':
    print('Realization-by-realization transfer checks:',check_transfer())
    print('Permanent homogeneous-coefficient checks:',check_coefficients())
    print('Component and pendant truncation checks:',check_truncation())
    print('Interior-box interpolation queries checked:',check_box_interpolation())
    print('All finite checks passed.')
