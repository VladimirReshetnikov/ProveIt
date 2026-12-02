#!/usr/bin/env python3
"""Finite exact checks of the combinatorial reductions, not the fast engine."""
from itertools import combinations, product
from collections import Counter
from random import Random


def subsets(a, k=None):
    a = tuple(a)
    return (s for r in (range(len(a)+1) if k is None else [k])
            for s in combinations(a, r))


def induced(edges, S):
    return tuple((v,w) for v,w in edges if v in S and w in S)


def components(V,E):
    todo=set(V); adj={v:set() for v in V}
    for v,w in E: adj[v].add(w); adj[w].add(v)
    ans=[]
    while todo:
        Q={todo.pop()}; stack=list(Q)
        while stack:
            for w in adj[stack.pop()] & todo:
                todo.remove(w); Q.add(w); stack.append(w)
        ans.append((len(Q),len(induced(E,Q))))
    return ans


def pseudo(V,E):
    C=components(V,E)
    return None if any(e>v for v,e in C) else sum(v==e for v,e in C)


def orientations(V,E):
    for states in product((0,1,2), repeat=len(E)):
        nxt={}; double=0; valid=True
        for (u,v),st in zip(E,states):
            arcs=([(u,v)] if st==0 else [(v,u)] if st==1 else [(u,v),(v,u)])
            double+=st==2
            for a,b in arcs:
                if a in nxt: valid=False; break
                nxt[a]=b
            if not valid: break
        if valid: yield nxt,double


def longcycles(V,nxt):
    done=set(); out=[]
    for v in V:
        path=[]; pos={}; w=v
        while w in nxt and w not in done and w not in pos:
            pos[w]=len(path); path.append(w); w=nxt[w]
        if w in pos:
            cyc=path[pos[w]:]
            if len(cyc)>=3: out.append(tuple(cyc))
        done.update(path)
    return out


def sign(V,pi):
    return (-1)**sum(pi[u]>pi[v] for u,v in combinations(sorted(V),2))


def blocksign(V,pi,blocks):
    ix={v:i for i,B in enumerate(blocks) for v in B}
    I=J=K=0; p=Counter((ix[v],ix[pi[v]]) for v in V)
    for u,v in combinations(sorted(V),2):
        if pi[u]>pi[v]:
            if ix[u]==ix[v]: I+=1
            elif ix[pi[u]]==ix[pi[v]]: J+=1
    for (i,j),a in p.items():
        for (ii,jj),b in p.items():
            if i<ii and j>jj: K+=a*b
    return (-1)**(I+J+K)


def marked_weight(V,nxt,C,roots=()):
    """Enumerate unions of eligible cycles, using actual inversion signs."""
    available=[cy for cy in C if not set(cy).intersection(roots)]
    total=0
    for marks in subsets(available):
        M=set(v for cy in marks for v in cy)
        pi={v:nxt[v] if v in M else v for v in V}
        blocks=[tuple(V[i:i+2]) for i in range(0,len(V),2)]
        assert sign(V,pi)==blocksign(V,pi,blocks)
        eps=(-1)**len(M)*sign(V,pi)
        assert eps==(-1)**len(marks)
        total+=eps
    return total


def signed(V,E,h=None):
    """If h=None, only tree normalization; else root-label cycle filter."""
    V=tuple(sorted(V)); total=0
    for nxt,dbl in orientations(V,E):
        C=longcycles(V,nxt)
        if h is None: total+=(-1)**dbl; continue
        # Conservation forces one label per long cycle. Root-neighbor guesses
        # are uniquely determined by a feasible orientation and its roots.
        for roots in subsets(V,h):
            for labels in product(range(h+1),repeat=len(C)):
                where={v:j for j,cy in enumerate(C) for v in cy}
                if any(r not in where or labels[where[r]]!=i+1
                       for i,r in enumerate(roots)): continue
                if any(l and min(cy)<roots[l-1] for cy,l in zip(C,labels)): continue
                if any(nxt[r]>=next(v for v in C[where[r]] if nxt[v]==r)
                       for r in roots): continue
                total+=(-1)**dbl*marked_weight(V,nxt,C,roots)
    return total


def partitions(V,E,d,method):
    count=0
    for colors in product(range(d),repeat=len(E)):
        parts=[tuple(e for e,c in zip(E,colors) if c==i) for i in range(d)]
        if method=='signed':
            w=1
            for P in parts: w*=signed(V,P,0)
        else: w=int(all(all(e==v-1 for v,e in components(V,P)) for P in parts))
        count+=w
    return count


def leaves(V,E,a,t,D,force=(),ban=()):
    V=set(V); E=tuple(E); adj={v:set() for v in V}
    for v,w in E: adj[v].add(w); adj[w].add(v)
    for H0 in subsets(sorted(V)):
        H=set(H0)
        if len(H)>2*a*len(V)//(t+1) or H.intersection(ban): continue
        F=H|set(force); U=V-F-set(ban)
        if F.intersection(ban): continue
        def branch(F,U):
            if len(induced(E,F))>a*len(V) or any(len(adj[v]&F)>t for v in F-H): return
            U={v for v in U if len(adj[v]&F)<=t}
            v=next((v for v in sorted(U) if len(adj[v]&U)>=D),None)
            if v is None:
                assert len(induced(E,F|U)) <= a*len(V)+len(V)*t+len(V)*D/2
                yield F,U,H; return
            N=adj[v]&U
            yield from branch(F,U-{v})
            for T in subsets(sorted(N)):
                if len(T)<=t: yield from branch(F|{v}|set(T), U-{v}-N)
        yield from branch(F,U)


def leaf_sets(V,E,a,t,D,force=(),ban=()):
    out=Counter()
    for F,U,H in leaves(V,E,a,t,D,force,ban):
        for T in subsets(sorted(U)):
            S=F|set(T); es=induced(E,S)
            if len(es)>a*len(V): continue
            deg=Counter(v for edge in es for v in edge)
            if H=={v for v in S if deg[v]>t}: out[tuple(sorted(S))]+=1
    return out


def reference_sets(V,E,a,force=(),ban=()):
    return Counter(S for S in subsets(V) if set(force)<=set(S) and not set(ban)&set(S)
                   and len(induced(E,set(S)))<=a*len(V))


def main():
    ntests=0
    for n in range(5):
        V=tuple(range(n)); allE=tuple(combinations(V,2))
        for E in subsets(allE):
            u=pseudo(V,E)
            assert signed(V,E)==(0 if u is None else 2**u)
            for h in range(2): assert signed(V,E,h)==int(u==h)
            assert partitions(V,E,2,'signed')==partitions(V,E,2,'direct')
            ntests+=1
    print(f'Whole-edge identities and ordered two-forest partitions: {ntests} exhaustive graphs on 0--4 vertices.')
    V=tuple(range(8)); E=((0,1),(0,2),(1,2),(2,3),(4,5),(4,6),(5,6),(6,7))
    assert pseudo(V,E)==2
    assert [signed(V,E,h) for h in range(4)]==[0,0,1,0]
    # Histogram across all induced subsets, including attached trees and two cycles.
    hist=Counter(); got=Counter()
    for S in subsets(V):
        es=induced(E,set(S)); u=pseudo(S,es)
        if u is not None: hist[len(S),u]+=1
        for h in range(3): got[len(S),h]+=signed(S,es,h)
    assert +got==hist
    print('Canonical root counts: two disjoint triangles with attached leaves; all 256 induced subsets, h=0,1,2.')
    rng=Random(20261202); ntests=0
    for n in range(2,9):
        V=tuple(range(n)); allE=tuple(combinations(V,2))
        for j in range(20):
            E=tuple(e for e in allE if rng.random()<j/19)
            for a in (1,2):
                force=(0,) if j%3==0 else (); ban=(n-1,) if j%4==0 else ()
                for t,D in ((2,3),(2,4),(3,5)):
                    assert leaf_sets(V,E,a,t,D,force,ban)==reference_sets(V,E,a,force,ban)
                    ntests+=1
    print(f'Disjoint density branching with pins and exact high-degree set: {ntests} comparisons.')
    for n in range(1,14):
        V=tuple(range(n))
        for _ in range(100):
            perm=list(V); rng.shuffle(perm); pi=dict(zip(V,perm))
            cuts=[0]+[i for i in range(1,n) if rng.randrange(2)]+[n]
            B=[V[a:b] for a,b in zip(cuts,cuts[1:])]
            assert blocksign(V,pi,B)==sign(V,pi)
    print('Block permutation sign factorization: 1300 random permutations and interval partitions.')
    print('All checks passed. No fast tensor-contraction implementation or runtime benchmark used.')

if __name__=='__main__': main()
