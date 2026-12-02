#!/usr/bin/env python3
"""Small-instance exhaustive validation. This is NOT the fast forest oracle.
Edges are triples (u,v,mask), with 1 = u->v, 2 = v->u, 3 = both.
Parallel edges have distinct list indices. Test instances are loopless.
"""
from itertools import product
from collections import Counter
from math import factorial, prod
import random


def directions(e):
    u,v,b=e
    if b&1: yield u,v,1
    if b&2: yield v,u,2


def direct(n, edges, s, t, first=None, profile=None, required=(), forbidden=()):
    """Enumerate trails by edge labels; optional closed-tour profile."""
    m=len(edges); adj=[[] for _ in range(n)]
    for i,e in enumerate(edges):
        for u,v,b in directions(e): adj[u].append((i,v,b))
    ans=Counter(); last={}; orientations={}
    def rec(u, used):
        if used==(1<<m)-1:
            if u!=t: return
            tree=set(e for v,e in last.items() if v!=s)
            if not set(required)<=tree or set(forbidden)&tree: return
            j=0 if profile is None else (len(tree&profile[1]) if profile[0]=='tree' else sum(orientations[i]==b for i,b in profile[1].items()))
            ans[j]+=1; return
        for i,v,b in adj[u]:
            if used>>i&1 or (not used and first is not None and (i,b)!=first): continue
            old=last.get(u); last[u]=i; orientations[i]=b
            rec(v,used|1<<i)
            if old is None: del last[u]
            else: last[u]=old
            del orientations[i]
    rec(s,0)
    return ans


def count_forests(adj, lists, stats):
    """Generic exhaustive oracle for the imported theorem on tiny graphs."""
    N=len(adj); choices=[]; ans=Counter(); indeg=[0]*N; nxt=[-1]*N
    allowed_in=[{i for o,i in ds} for ds in lists]
    maxin=[max(a) for a in allowed_in]
    for u in range(N):
        os={o for o,i in lists[u]}
        choices.append(([-1] if 0 in os else [])+(adj[u] if 1 in os else []))
    # Enumerate vertices with fewer outgoing choices first, no effect on count.
    order=sorted(range(N), key=lambda u:len(choices[u]))
    def rec(k):
        if k==N:
            if any((int(nxt[u]>=0),indeg[u]) not in lists[u] for u in range(N)): return
            ans[sum(stats[u](int(nxt[u]>=0),indeg[u]) for u in range(N))]+=1
            return
        u=order[k]
        for v in choices[u]:
            if v>=0:
                if indeg[v]>=maxin[v]: continue
                # Previously assigned edges cannot form a directed cycle.
                w=v
                while w>=0 and w!=u: w=nxt[w]
                if w==u: continue
                indeg[v]+=1
            nxt[u]=v; rec(k+1); nxt[u]=-1
            if v>=0: indeg[v]-=1
    rec(0)
    return ans


def restrict_first(edges,first):
    edges=list(edges)
    if first is not None:
        i,b=first; u,v,mask=edges[i]
        if not b&mask: return None
        edges[i]=(u,v,b)
    return edges


def incidence(n,edges,r,first=None,profile=None,required=(),forbidden=()):
    if not edges: return Counter({0:1}) if first is None else Counter()
    edges=restrict_first(edges,first)
    if edges is None: return Counter()
    deg=[0]*n
    for u,v,b in edges:
        assert u!=v
        deg[u]+=1; deg[v]+=1
    if not deg[r] or any(d%2 for d in deg): return Counter()
    if first is not None:
        i,b=first; u,v,_=edges[i]
        if (u if b==1 else v)!=r: return Counter()
    # Remove isolated vertices; keep edge indices.
    vs=[v for v in range(n) if deg[v]]; ren={v:i for i,v in enumerate(vs)}
    deg=[deg[v] for v in vs]; n=len(vs); r=ren[r]
    edges=[(ren[u],ren[v],b) for u,v,b in edges]; m=len(edges)
    adj=[[] for _ in range(n+m)]; lists=[{(int(v!=r),deg[v]//2)} for v in range(n)]+[set() for _ in edges]
    stats=[lambda o,i:0 for _ in adj]; const=0
    def add_port():
        i=len(adj); adj.append([]); lists.append({(1,0),(1,1)}); stats.append(lambda o,i:0); return i
    for e,(u,v,b) in enumerate(edges):
        w=n+e; shift=0
        ports=(profile is not None and profile[0]=='orient' and b==3)
        for tail,head,d in directions((u,v,b)):
            adj[tail].append(w)
            if ports:
                p=add_port(); adj[w].append(p); adj[p].extend([head,w]); shift=1
                if profile[1].get(e)==d: stats[p]=lambda o,i:i
            else:
                adj[w].append(head)
                if profile is not None and profile[0]=='orient' and profile[1].get(e)==d: const+=1
        allowed={0,1}
        if e in required: allowed&={1}
        if e in forbidden: allowed&={0}
        lists[w]={(1,shift+i) for i in allowed}
        if not lists[w]: return Counter()
        if profile is not None and profile[0]=='tree' and e in profile[1]: stats[w]=lambda o,i:i
    c=prod(factorial(d//2-1) for d in deg)*(deg[r]//2 if first is None else 1)
    return Counter({i+const:c*v for i,v in count_forests(adj,lists,stats).items()})


def core(n,edges,r,first=None):
    """Return compressed loopless graph, first-edge relabeling, or None."""
    if not edges: return n,list(edges),r,first
    edges=restrict_first(edges,first)
    if edges is None: return None
    adj=[[] for _ in range(n)]
    for i,(u,v,b) in enumerate(edges):
        adj[u].append((i,v,1));adj[v].append((i,u,2))
    if not adj[r] or any(len(a)%2 for a in adj): return None
    seen={r};stack=[r]
    while stack:
        u=stack.pop()
        for i,v,b in adj[u]:
            if v not in seen: seen.add(v);stack.append(v)
    if any(a and u not in seen for u,a in enumerate(adj)): return None
    keep={r}|{u for u,a in enumerate(adj) if len(a)>=4}
    if first is not None:
        i,b=first;u,v,_=edges[i]
        if (u if b==1 else v)!=r: return None
        keep.update([u,v])
    ren={v:i for i,v in enumerate(sorted(keep))};new_n=len(keep);new=[];used=set();new_first=None
    for u in sorted(keep):
        for i,v,d in adj[u]:
            if i in used: continue
            chain=[]; a=u; e=i; b=d
            while True:
                chain.append((e,b));used.add(e)
                if v in keep: break
                e2,v2,b2=next(x for x in adj[v] if x[0]!=e)
                a=v;e=e2;v=v2;b=b2
            fw=all(edges[e][2]&b for e,b in chain)
            bw=all(edges[e][2]&(3-b) for e,b in chain)
            mask=int(fw)+2*int(bw)
            if not mask:return None
            U,V=ren[u],ren[v]
            if first is not None and first[0] in {e for e,b in chain}:
                assert len(chain)==1 and U!=V
                new_first=(len(new),1 if chain[0][1]==first[1] else 2)
            if U==V:
                new.extend([(U,new_n,mask),(new_n,U,mask)]);new_n+=1
            else: new.append((U,V,mask))
    assert len(used)==len(edges)
    beta=len(edges)-len(seen)+1
    assert len(new)<=4*beta and len(new)-new_n+1==beta
    return new_n,new,ren[r],new_first


def fast_reduction_reference(n,edges,s,t,first=None):
    if not edges: return int(s==t and first is None)
    if s!=t:
        assert first is None
        first=(len(edges),1);edges=list(edges)+[(t,s,1)];s=t
    z=core(n,edges,s,first)
    if z is None: return 0
    n2,e2,r2,f2=z
    return incidence(n2,e2,r2,f2)[0]


def check():
    rng=random.Random(20261202); tests=0; profiles=0
    base=[(3,[(0,1,3),(1,2,3),(2,0,3)]),
          (4,[(0,1,3),(1,2,3),(2,0,3),(0,3,3),(0,3,3)]),
          (2,[(0,1,3)]*4),(4,[(0,1,3),(1,0,3),(2,3,3),(3,2,3)]),
          (3,[(0,1,1),(1,2,1),(2,0,1)]),
          (4,[(0,1,1),(1,2,2),(2,3,3),(3,0,3)]),
          (3,[]),(4,[(0,1,3),(1,2,3)])]
    for _ in range(100):
        n=rng.randint(2,5);e=[]
        for _ in range(rng.randint(0,7)):
            u,v=rng.sample(range(n),2);e.append((u,v,rng.choice([1,2,3,3,3])))
        base.append((n,e))
    # additional even-degree connected examples as unions of cycles
    for _ in range(45):
        n=rng.randint(2,5);e=[]
        for _ in range(rng.randint(1,2)):
            cycle=rng.sample(range(n),rng.randint(2,n))
            e.extend((u,v,rng.choice([1,2,3,3,3,3])) for u,v in zip(cycle,cycle[1:]+cycle[:1]))
        if len(e)<=8:base.append((n,e))
    for n,e in base:
        for s,t in [(0,0),(0,n-1),(n-1,n-1)]:
            want=direct(n,e,s,t)[0];got=fast_reduction_reference(n,e,s,t)
            assert got==want,(n,e,s,t,got,want); tests+=1
        if e:
            for u,v,b in directions(e[0]):
                first=(0,b);want=direct(n,e,u,u,first)[0]
                assert fast_reduction_reference(n,e,u,u,first)==want;tests+=1
            S={i for i in range(len(e)) if rng.randrange(2)}
            ref={i:rng.choice([1,2]) for i in S}; A=set();B=set()
            for i in range(len(e)):
                z=rng.randrange(5)
                if z==0:A.add(i)
                if z==1:B.add(i)
            for profile in [('tree',S),('orient',ref)]:
                got=incidence(n,e,0,profile=profile,required=A,forbidden=B)
                want=direct(n,e,0,0,profile=profile,required=A,forbidden=B)
                assert got==want,(n,e,profile,A,B,got,want);profiles+=1
    # K5 has 132 circuits modulo rotation and reversal, or starting on 0->1.
    e=[(u,v,3) for u in range(5) for v in range(u+1,5)]
    assert direct(5,e,0,0,(0,1))[0]==132
    assert fast_reduction_reference(5,e,0,0,(0,1))==132
    # Nontrivial port profiles, without random constraints causing zero counts.
    e=[(0,1,3),(1,2,3),(2,0,3),(0,1,3),(1,2,3),(2,0,3)]
    for profile in [('tree',{0,2,4}),('orient',{i:1 for i in range(len(e))})]:
        got=incidence(3,e,0,profile=profile);want=direct(3,e,0,0,profile=profile)
        assert got==want and sum(got.values())>0;profiles+=1
        print(profile[0]+' profile on doubled triangle:',dict(sorted(got.items())))
    # A long subdivided cycle (cycle rank one): no recursive brute enumeration needed.
    n=1001;e=[(i,(i+1)%n,3) for i in range(n)]
    assert fast_reduction_reference(n,e,0,0)==2
    assert len(core(n,e,0)[1])==2
    print('Long cycle: 1001 edges -> 2 core edges, two rooted tours')
    print(f'PASS: {tests} mixed closed/open/fixed-first comparisons, {profiles} profile comparisons, K5=132, long cycle.')

if __name__=='__main__': check()
