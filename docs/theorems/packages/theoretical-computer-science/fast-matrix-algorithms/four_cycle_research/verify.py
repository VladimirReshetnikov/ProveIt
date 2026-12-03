#!/usr/bin/env python3
"""Exact finite check of degree partition, trace correction and AD.
Uses classical matrix multiplication, not the imported fast backend.
All graph-dependent branches depend only on the fixed support.
"""
from collections import Counter
from itertools import combinations, product
from math import prod
import random


def plus(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[0],-a[1])
def times(a,b): return (a[0]*b[0],a[0]*b[1]+a[1]*b[0])

class Tape:
    def __init__(self):
        self.val=[]; self.ops=[]; self.zero=self.const(0)
    def leaf(self,a,b=0):
        i=len(self.val); self.val.append((a,b)); self.ops.append(None); return i
    def const(self,a): return self.leaf(a)
    def gate(self,op,a,b):
        i=len(self.val); x,y=self.val[a],self.val[b]
        self.val.append(plus(x,y) if op=='+' else plus(x,neg(y)) if op=='-' else times(x,y))
        self.ops.append((op,a,b)); return i
    def add(self,a,b): return self.gate('+',a,b)
    def sub(self,a,b): return self.gate('-',a,b)
    def mul(self,a,b): return self.gate('*',a,b)
    def total(self,items):
        s=self.zero
        for x in items: s=self.add(s,x)
        return s
    def reverse(self,out):
        adj=[(0,0)]*len(self.val); adj[out]=(1,0)
        for i in range(len(self.val)-1,-1,-1):
            op=self.ops[i]
            if op is None: continue
            code,a,b=op; v=adj[i]
            if code=='+': x,y=v,v
            elif code=='-': x,y=v,neg(v)
            else: x,y=times(v,self.val[b]),times(v,self.val[a])
            adj[a]=plus(adj[a],x); adj[b]=plus(adj[b],y)
        return adj


def solve(n,edges,w,h,cutoffs=None):
    """Return (cycle sum, gradient, Hessian-vector, branch counter).
    Graph is simple; edges are unique sorted pairs. No numeric-zero pruning.
    Cutoff override is used only to exercise every strategy on small graphs.
    """
    t=Tape(); adj=[{} for _ in range(n)]; inputs=[]
    for (u,v),x,y in zip(edges,w,h):
        assert 0<=u<v<n and v not in adj[u]
        k=t.leaf(x,y); inputs.append(k); adj[u][v]=adj[v][u]=k
    m=len(edges); base=max(2,m)
    # Rational exponent tau=441/1000, compared without floating point.
    def classify(d):
        if cutoffs is not None:
            lo,hi=cutoffs; return 0 if d<=lo else 1 if d<=hi else 2
        return 0 if d**2000<=base**441 else 1 if d**1000<=base**441 else 2
    groups=[[v for v in range(n) if adj[v] and classify(len(adj[v]))==i] for i in range(3)]
    sets=list(map(set,groups)); stats=Counter()
    def sparse(a,b,c):
        stats['sparse_paths']+=1; out={}
        for v in groups[b]:
            for u,uv in adj[v].items():
                if u not in sets[a]: continue
                for z,vz in adj[v].items():
                    if z not in sets[c]: continue
                    key=(u,z); k=t.mul(uv,vz)
                    out[key]=t.add(out.get(key,t.zero),k)
        return out
    def dense(a,b,c):
        stats['dense_paths']+=1
        # Replace this triple loop by a fixed fast rectangular bilinear circuit.
        return {(u,z):t.total(t.mul(adj[u].get(v,t.zero),adj[v].get(z,t.zero))
                              for v in groups[b]) for u in groups[a] for z in groups[c]}
    def diagonal(a,b,c,d):
        p=(dense if b==2 else sparse)(a,b,c)
        q=(dense if d==2 else sparse)(a,d,c)
        return t.total(t.mul(p[k],q[k]) for k in p.keys() & q.keys())
    def adjacent(a,b,c,d):
        # Low central edge a--b; preceding d and following c are unrestricted.
        ans=t.zero
        for u in groups[a]:
            for v,uv in adj[u].items():
                if v not in sets[b]: continue
                for z,vz in adj[v].items():
                    if z not in sets[c]: continue
                    for x,xu in adj[u].items():
                        if x not in sets[d] or x not in adj[z]: continue
                        ans=t.add(ans,t.mul(t.mul(uv,vz),t.mul(adj[z][x],xu)))
        return ans
    def class_sum(c):
        if any(not groups[x] for x in c): return t.zero
        for i in range(4):
            if c[i]==c[(i+1)%4]==0:
                stats['adjacent_low']+=1
                return adjacent(*(c[(i+j)%4] for j in range(4)))
        for i in (0,1):
            r=tuple(c[(i+j)%4] for j in range(4))
            if r[1]!=2 and r[3]!=2:
                stats['two_sparse']+=1; return diagonal(*r)
        # At least one high vertex on each parity; some adjacent high pair.
        for i in range(4):
            for s in (1,-1):
                r=tuple(c[(i+s*j)%4] for j in range(4))
                if r[0]==r[1]==2 and r[2]!=0:
                    stats['rectangular']+=1; return diagonal(*r)
        raise AssertionError(c)
    tr=t.total(class_sum(c) for c in product(range(3),repeat=4))
    sq={k:t.mul(k,k) for k in inputs}
    repeat=t.total(t.mul(s,s) for s in (t.total(sq[k] for k in row.values()) for row in adj))
    inter=t.total(t.mul(q,q) for q in sq.values()); two=t.const(2)
    out=t.add(t.sub(tr,t.mul(two,repeat)),t.mul(two,inter))
    reverse=t.reverse(out)
    allvals=[t.val[out][0],t.val[out][1]]+[v for k in inputs for v in reverse[k]]
    assert all(v%8==0 for v in allvals)
    val=t.val[out][0]//8; grad=[reverse[k][0]//8 for k in inputs]; hv=[reverse[k][1]//8 for k in inputs]
    assert t.val[out][1]//8==sum(x*y for x,y in zip(grad,h))
    return val,grad,hv,stats


def brute(n,edges,w,h):
    idx={e:i for i,e in enumerate(edges)}; value=0; g=[0]*len(edges); hv=[0]*len(edges)
    for a,b,c,d in combinations(range(n),4):
        for cycle in ((a,b,c,d),(a,b,d,c),(a,c,b,d)):
            e=[tuple(sorted((cycle[j],cycle[(j+1)%4]))) for j in range(4)]
            if not all(k in idx for k in e): continue
            p=[idx[k] for k in e]; value+=prod(w[k] for k in p)
            for i in p:
                others=[k for k in p if k!=i]; g[i]+=prod(w[k] for k in others)
                hv[i]+=sum(h[j]*prod(w[k] for k in others if k!=j) for j in others)
    return value,g,hv


def test():
    rng=random.Random(20261201); count=0; stats=Counter()
    def check(n,edges,w,h,cutoffs=None):
        nonlocal count
        a,g,hv,s=solve(n,edges,w,h,cutoffs); stats.update(s)
        assert (a,g,hv)==brute(n,edges,w,h),(n,edges,w,h,cutoffs)
        # Exact single-edge deletion via multilinearity.
        if edges:
            i=rng.randrange(len(edges)); x=w.copy(); x[i]=0
            assert brute(n,edges,x,h)[0]==a-w[i]*g[i]
        count+=1
    # Exhaust every labeled simple graph on five vertices, with signed weights.
    es=list(combinations(range(5),2))
    for mask in range(1<<len(es)):
        e=[x for i,x in enumerate(es) if mask>>i&1]
        w=[rng.randint(-3,3) for _ in e]; h=[rng.randint(-2,2) for _ in e]
        check(5,e,w,h); check(5,e,w,h,(1,2))
    for _ in range(200):
        n=rng.randrange(4,12); p=rng.random()
        e=[x for x in combinations(range(n),2) if rng.random()<p]
        w=[rng.randint(-5,5) for _ in e]; h=[rng.randint(-5,5) for _ in e]
        check(n,e,w,h); check(n,e,w,h,(2,4)); check(n,e,[1]*len(e),[1]*len(e),(1,3))
    # Five evaluations recover each edge-conditioned marked-set distribution.
    # Lagrange interpolation is avoided in this check: compare every value
    # against an independently enumerated coefficient vector. Degree <=4
    # and five distinct evaluation points imply equality of polynomials.
    hist_checks=0
    for _ in range(60):
        n=rng.randrange(4,10); e=[x for x in combinations(range(n),2) if rng.random()<0.65]
        idx={x:i for i,x in enumerate(e)}; mark=[rng.randrange(2) for _ in e]
        w=[rng.randint(-3,3) for _ in e]; hist=[[0]*5 for _ in e]; total=[0]*5
        for a,b,c,d in combinations(range(n),4):
            for cyc in ((a,b,c,d),(a,b,d,c),(a,c,b,d)):
                pairs=[tuple(sorted((cyc[j],cyc[(j+1)%4]))) for j in range(4)]
                if not all(p in idx for p in pairs): continue
                p=[idx[k] for k in pairs]; j=sum(mark[k] for k in p); v=prod(w[k] for k in p)
                total[j]+=v
                for k in p: hist[k][j]+=v
        for z in range(5):
            x=[v*(z if q else 1) for v,q in zip(w,mark)]
            val,g,_,st=solve(n,e,x,[0]*len(e),(1,3)); stats.update(st)
            assert val==sum(c*z**j for j,c in enumerate(total))
            assert [v*a for v,a in zip(x,g)]==[sum(c*z**j for j,c in enumerate(row)) for row in hist]
            hist_checks+=1
    print(f'{hist_checks} exact marked-edge polynomial evaluation checks passed.')
    assert all(stats[k] for k in ('adjacent_low','two_sparse','rectangular','dense_paths','sparse_paths'))
    print(f'{count} exact (value, gradient, Hessian-vector) checks passed.')
    print('Strategy invocations:',dict(sorted(stats.items())))
    print('All checks use exact integer arithmetic; no fast multiplication backend was executed.')

if __name__=='__main__': test()
