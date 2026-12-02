#!/usr/bin/env python3
"""Finite checks for the switched-wire coarsening note (stdlib only).

Checks discrete identities, routing capacities and displayed sufficient
conditions. Does not evaluate an unknown spectral point or prove EP.
"""
from itertools import product
from math import comb, log2, ceil
from collections import deque


def B(h, s):
    return h*s - s*s//4


def compositions(n, k):
    if k == 1:
        if n >= 1:
            yield (n,)
        return
    for a in range(1, n-k+2):
        for tail in compositions(n-a, k-1):
            yield (a,)+tail


def tree_from_prufer(code, n):
    deg = [1]*n
    for a in code:
        deg[a] += 1
    edges = []
    for a in code:
        v = next(i for i in range(n) if deg[i] == 1)
        edges.append((a, v))
        deg[a] -= 1
        deg[v] -= 1
    edges.append(tuple(i for i in range(n) if deg[i] == 1))
    return edges


def cut_sides(edges, n):
    adj = [[] for _ in range(n)]
    for i, (a,b) in enumerate(edges):
        adj[a].append((b,i)); adj[b].append((a,i))
    sides = []
    for i, (a,b) in enumerate(edges):
        seen = {a}; stack = [a]
        while stack:
            v = stack.pop()
            for w,j in adj[v]:
                if j != i and w not in seen:
                    seen.add(w); stack.append(w)
        assert b not in seen
        sides.append(seen)
    return sides


def check_weighted_trees():
    count = 0
    # All labeled trees on 2..5 vertices, all positive integer weights
    # summing to 2h for h=2..5.
    for h in range(2, 6):
        for n in range(2, min(5,2*h)+1):
            for code in product(range(n), repeat=n-2):
                edges = tree_from_prufer(code,n)
                sides = cut_sides(edges,n)
                for w in compositions(2*h,n):
                    a = [min(sum(w[i] for i in S),2*h-sum(w[i] for i in S)) for S in sides]
                    deficits = sorted(h-x for x in a)
                    assert all(d >= i//2 for i,d in enumerate(deficits,1))
                    assert sum(a) <= B(h,n-1)
                    count += 1
    return count


def partitions(n):
    """Restricted-growth strings, one per set partition."""
    def rec(prefix, largest):
        if len(prefix) == n:
            yield tuple(prefix); return
        for c in range(largest+2):
            yield from rec(prefix+[c], max(largest,c))
    yield from rec([0],0)


def quotient_tree(colors):
    n = max(colors)+1
    adj = [set() for _ in range(n)]
    for a,b in zip(colors,colors[1:]):
        if a!=b:
            adj[a].add(b); adj[b].add(a)
    seen={0}; queue=deque([0]); tree=[]
    while queue:
        a=queue.popleft()
        for b in sorted(adj[a]):
            if b not in seen:
                seen.add(b);queue.append(b);tree.append((a,b))
    assert len(seen)==n
    return tree


def check_routing():
    count=0
    n=6; h=n//2
    for c in partitions(n):
        u=max(c)
        if not u:
            count+=1; continue
        tree=quotient_tree(c)
        sides=cut_sides(tree,u+1)
        loads=[sum((c[i] in S)!=(c[n-1-i] in S) for i in range(h)) for S in sides]
        assert all(k<=h for k in loads)
        assert sum(loads)<=B(h,u)
        # Exact n_target=h: one source per k_e, h labels per source.
        for nt in [1,2,h,h+1,2*h+3]:
            copies=[(nt*k+h-1)//h for k in loads]
            assert all(h*m>=nt*k for m,k in zip(copies,loads))
            assert sum(copies)<=nt*B(h,u)/h+u+1e-9
        assert sum((h*k+h-1)//h for k in loads)==sum(loads)
        count+=1
    return count


def check_path():
    count=0; strict=0
    for h in range(2,151):
        n=2*h; L=n-1
        A=log2(L); Q=2*h*h*ceil(A)+1
        cuts=sorted(range(1,n), key=lambda j:(-min(j,n-j),j))
        for s in range(1,L+1):
            chosen=cuts[:s]
            S=set(chosen)
            colors=[sum(j<=v for j in S) for v in range(n)]
            total=sum(abs(colors[i]-colors[n-1-i]) for i in range(h))
            assert total==sum(min(j,n-j) for j in S)==B(h,s)
            count+=1
            if s<L:
                diff=B(h,s+1)-B(h,s)
                assert diff==h-(s+1)//2 and diff>=1
                # Exact integer sufficient certificate with ceil(A)>=A.
                assert h*Q*diff > B(h,s)*(s+1)*ceil(A)
                strict+=1
    return count,strict


def check_types():
    # Verify multinomial cardinality by explicit enumeration at small u,m.
    count=0
    for u in range(1,5):
        for m in range(1,4):
            if u*m>8: continue
            observed=sum(all(w.count(i)==m for i in range(u)) for w in product(range(u),repeat=u*m))
            predicted=1
            for i in range(1,u+1): predicted*=comb(i*m,m)
            assert observed==predicted
            count+=1
    return count


def log_source(L,s,K):
    # stable log2(s*2**(K/s)+L-s), including enormous K
    a=log2(s)+K/s
    if L==s: return a
    b=log2(L-s)
    m=max(a,b)
    return m+log2(2**(a-m)+2**(b-m))


def bounds(h,s,Q):
    L=2*h-1; K=h*Q; A=log2(L)
    # Optimize explicit central placement over all allowed smaller coarsenings.
    low=max(Q*B(h,t)/(t*log_source(L,t,K)) for t in range(1,s+1))
    high=min(B(h,s)/h,K/A,max(min(u,K/(K/u+log2(u))) for u in range(1,s+1)))
    f=K/(K/s+A)
    assert low<=high+1e-8*max(1,high)
    return low,high,f


def main():
    print('Weighted-tree cases:',check_weighted_trees())
    print('All set partitions of the 6-vertex path:',check_routing())
    a,b=check_path();print('Central-cut identities:',a);print('Strict adjacent-level integer certificates:',b)
    print('Multinomial word-count cases:',check_types())
    print('\nBinary examples: rigorous lower/upper bounds (numerically evaluated), harmonic asymptotic')
    print('N        r       lower        upper      harmonic')
    for h in [16,128,1024,8192]:
        L=2*h-1
        for s in sorted({1,2,max(1,int(h/log2(L))),L}):
            low,high,f=bounds(h,s,1)
            print(f'{2*h:<8} {s+1:<7} {low:12.6f} {high:12.6f} {f:12.6f}')
    print('\nPASS (finite discrete checks only; EP is imported).')

if __name__=='__main__':
    main()
