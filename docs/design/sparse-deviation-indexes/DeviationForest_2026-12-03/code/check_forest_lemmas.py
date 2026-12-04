"""Independent exhaustive checks of the virtual-tree lemmas (small labelled trees).

Standard-library only; no implementation code is imported. The oracle recomputes
the full pairwise LCA closure and the full expanded-forest components from scratch.
"""
from itertools import product, combinations
from pathlib import Path
import json


def trees(n):
    if n == 1:
        yield []
        return
    for word in product(range(n), repeat=max(0, n-2)):
        deg = [1]*n
        for a in word:
            deg[a] += 1
        edges = []
        for a in word:
            b = next(i for i in range(n) if deg[i] == 1)
            edges.append((a,b))
            deg[a] -= 1
            deg[b] -= 1
        ends = [i for i in range(n) if deg[i] == 1]
        edges.append(tuple(ends))
        yield edges


class Baseline:
    def __init__(self,n,edges):
        self.n = n
        adj = [[] for _ in range(n)]
        for a,b in edges:
            adj[a].append(b)
            adj[b].append(a)
        self.par = [-1]*n
        self.dep = [0]*n
        self.tin = [0]*n
        self.tout = [0]*n
        self.sub = [set() for _ in range(n)]
        self.W = [0]*n
        self.mu = [((-1)**v)*(v+1) for v in range(n)]
        self.tick = 0
        def dfs(v,p):
            self.par[v]=p
            self.tin[v]=self.tick
            self.tick += 1
            self.sub[v].add(v)
            self.W[v]=self.mu[v]
            for u in sorted(adj[v]):
                if u==p:
                    continue
                self.dep[u]=self.dep[v]+1
                dfs(u,v)
                self.sub[v].update(self.sub[u])
                self.W[v]+=self.W[u]
            self.tout[v]=self.tick
        dfs(0,-1)

    def lca(self,a,b):
        while self.dep[a]>self.dep[b]:
            a=self.par[a]
        while self.dep[b]>self.dep[a]:
            b=self.par[b]
        while a!=b:
            a=self.par[a]
            b=self.par[b]
        return a

    def closure(self,M):
        A=set(M)|{0}
        for a,b in combinations(sorted(A),2):
            A.add(self.lca(a,b))
        return A

    def parent_map(self,A):
        ans={0:None}
        for x in A-{0}:
            p=self.par[x]
            while p not in A:
                p=self.par[p]
            ans[x]=p
        return ans

    def masses(self,A,P):
        mass={a:self.W[a] for a in A}
        for c,p in P.items():
            if p is not None:
                mass[p]-=self.W[c]
        return mass


def insert(T,A,P,M,x,mass):
    assert x not in M
    B=set(A)
    Q=dict(P)
    mm=dict(mass)
    if x in A:
        return B,Q,mm
    before=[a for a in A if T.tin[a]<T.tin[x]]
    after=[a for a in A if T.tin[a]>T.tin[x]]
    near=[max(before,key=lambda a:T.tin[a])]
    if after:
        near.append(min(after,key=lambda a:T.tin[a]))
    t=max((T.lca(x,a) for a in near),key=lambda a:T.dep[a])
    if t not in A:
        c=min((a for a in A if T.tin[a]>T.tin[t]),key=lambda a:T.tin[a])
        a=Q[c]
        assert a is not None and t in T.sub[a] and c in T.sub[t]
        B.add(t)
        Q[t]=a
        Q[c]=t
        mm[a]+=T.W[c]-T.W[t]
        mm[t]=T.W[t]-T.W[c]
    if t!=x:
        B.add(x)
        Q[x]=t
        mm[t]-=T.W[x]
        mm[x]=T.W[x]
    return B,Q,mm


def delete(T,A,P,M,x,mass):
    assert x in M and x!=0
    B=set(A)
    Q=dict(P)
    mm=dict(mass)
    marks=M-{x}
    removed=0
    while x!=0 and x not in marks:
        children=[c for c,p in Q.items() if p==x]
        if len(children)>=2:
            break
        a=Q[x]
        assert a is not None
        if children:
            c=children[0]
            Q[c]=a
            mm[a]+=T.W[x]-T.W[c]
            mm.pop(x)
            Q.pop(x)
            B.remove(x)
            removed+=1
            break
        mm[a]+=T.W[x]
        mm.pop(x)
        Q.pop(x)
        B.remove(x)
        removed+=1
        x=a
    assert removed<=2
    return B,Q,mm


def comps(V,E):
    adj={v:[] for v in V}
    for a,b in E:
        adj[a].append(b)
        adj[b].append(a)
    C={}
    for v in V:
        if v in C:
            continue
        C[v]=v
        todo=[v]
        while todo:
            a=todo.pop()
            for b in adj[a]:
                if b not in C:
                    C[b]=v
                    todo.append(b)
    return C


def main():
    counts=dict(trees=0,mark_sets=0,insertions=0,deletions=0,cut_forests=0,block_partitions=0)
    for n in range(1,7):
        for edges in trees(n):
            counts['trees']+=1
            T=Baseline(n,edges)
            for mask in range(1<<(n-1)):
                M={0}|{v for v in range(1,n) if mask>>(v-1)&1}
                A=T.closure(M)
                P=T.parent_map(A)
                mm=T.masses(A,P)
                counts['mark_sets']+=1
                assert len(A)<=2*len(M)-1
                # Verify every block directly, including negative vertex weights.
                blocks={a:set(T.sub[a]) for a in A}
                for c,p in P.items():
                    if p is not None:
                        blocks[p].difference_update(T.sub[c])
                assert sum(map(len,blocks.values()))==n
                assert set().union(*blocks.values())==set(range(n))
                for a,B in blocks.items():
                    assert a in B and sum(T.mu[v] for v in B)==mm[a]
                    assert all(v==a or T.par[v] in B for v in B)
                counts['block_partitions']+=1
                for x in range(1,n):
                    if x not in M:
                        B,Q,nn=insert(T,A,P,M,x,mm)
                        expected=T.closure(M|{x})
                        assert B==expected and Q==T.parent_map(expected)
                        assert nn==T.masses(B,Q)
                        assert len(B-A)<=2
                        old={(p,c) for c,p in P.items() if p is not None}
                        new={(p,c) for c,p in Q.items() if p is not None}
                        assert len(old-new)<=1 and len(new-old)<=3
                        counts['insertions']+=1
                    else:
                        B,Q,nn=delete(T,A,P,M,x,mm)
                        expected=T.closure(M-{x})
                        assert B==expected and Q==T.parent_map(expected)
                        assert nn==T.masses(B,Q)
                        assert len(A-B)<=2
                        old={(p,c) for c,p in P.items() if p is not None}
                        new={(p,c) for c,p in Q.items() if p is not None}
                        assert len(old-new)<=3 and len(new-old)<=1
                        counts['deletions']+=1
            # Exhaustively remove every subset of the baseline edges. Mark all
            # cut endpoints, then compare full versus compressed components and
            # component masses. Every omitted vertex must remain represented.
            E=[(T.par[v],v) for v in range(1,n)]
            for mask in range(1<<(n-1)):
                D={e for i,e in enumerate(E) if mask>>i&1}
                M={0}|{a for e in D for a in e}
                A=T.closure(M)
                P=T.parent_map(A)
                S={(p,c) for c,p in P.items() if p is not None}-D
                mm=T.masses(A,P)
                full=comps(range(n),set(E)-D)
                core=comps(A,S)
                assert len(set(full.values()))==len(set(core.values()))
                for a in A:
                    assert sum(T.mu[v] for v in range(n) if full[v]==full[a])==sum(mm[b] for b in A if core[b]==core[a])
                    for b in A:
                        assert (full[a]==full[b])==(core[a]==core[b])
                assert all(any(full[v]==full[a] for a in A) for v in range(n))
                counts['cut_forests']+=1
    result={'status':'passed','scope':'Every labelled tree of 1 through 6 vertices, rooted at 0; every root-containing marked set; every possible individual mark insertion/deletion; every subset of baseline edge cuts. Negative static vertex weights included.','counts':counts}
    out=Path(__file__).resolve().parents[1] / 'results' / 'forest_lemma_checks.json'
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
