#!/usr/bin/env python3
"""Finite regression checks; no fast imported matrix multiplication or proof assistant.
The recurrence calculation uses floats, but the balanced-lattice certificates
use exact Fraction arithmetic. Weighted graph identities use exact integers.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import log, sqrt, prod, isclose
import random

P = log(9/5)/log(3/2)

def omega(a,b,c):
    x,y,z=sorted((a,b,c),reverse=True)
    if not z: return x+y
    return x+y+max(0,(x+y)*z-x*y)**2/(4*x*y*z)

def partitions(k):
    for a in range(1,k//3+1):
        for b in range(a,(k-a)//2+1):
            yield a,b,k-a-b

def optimum(h,limit):
    """Optimize all triples, independently of the proved power envelope."""
    F={2:2.0} if h==1 else {}
    for k in range(max(h+1,3),limit+1):
        ell=k-h
        best=1.0
        for abc in partitions(k):
            params=[(a<ell,F[k-a] if a<ell else a/ell) for a in abc]
            def feasible(f):
                y=[max(0.,1-v/f) if light else v*(1-1/f) for light,v in params]
                return omega(*y)<=1.
            if not feasible(best): continue
            lo,hi=best,max(2.,2*best)
            while feasible(hi): lo,hi=hi,2*hi
            for _ in range(40):
                mid=(lo+hi)/2
                if feasible(mid): lo=mid
                else: hi=mid
            best=max(best,lo)
        F[k]=best
    return F

def exponent_tests():
    print(f'p = {P:.14f}')
    # Exact balanced feasible points on the geometric lattice. The reverse
    # inequality in the paper, not this script, proves global optimality.
    assert omega(Q(1),Q(1),Q(1))==Q(9,4)
    assert omega(Q(2),Q(1),Q(1))==Q(25,8)
    for j in range(1,9):
        h,k=2**j,3**j
        f=Q(9,5)**j
        e=f/(f-1)
        if j==1:
            assert omega(Q(1),Q(1),Q(1))/e==1
        else:
            child=f*Q(5,9)
            x=(child-1)/(f-1)
            assert 0<x<1
            assert 1+x/(child-1)==e
            assert omega(1-x,1-x,1-x)==e
        print(f'exact lattice witness h={h:3d}, k={k:4d}: e={e} ({float(e):.12f})')
    # Floating regression check across all splits for small h and k.
    cases=0
    for h,limit in [(1,36),(2,36),(4,36),(8,36),(16,81)]:
        Fs=optimum(h,limit)
        for k,f in Fs.items():
            assert f <= (k/h)**P+1e-8*max(1.,f),(h,k,f)
            if k>=2*h:
                assert f>=((k+2)/(7*h))**P-1e-9
            cases+=1
        for j in range(1,10):
            if h%2**j==0 and h*3**j//2**j<=limit:
                k=h*3**j//2**j
                assert isclose(Fs[k],(9/5)**j,rel_tol=1e-9),(h,k,Fs[k])
        print(f'optimized all splits for h={h}, k<= {limit}: F({limit})={Fs[limit]:.10f}')
    print(f'{cases} numerical recurrence optima checked against the proved bound')
    # Simplex and sublevel checks are only numerical regression tests.
    count=0; smallest=2.
    for a in range(301):
        for b in range(301-a):
            r=(a/300,b/300,(300-a-b)/300)
            w=omega(*(1-(1-u)**P for u in r))
            assert w>=1-1e-12,(r,w)
            smallest=min(smallest,w);count+=1
    print(f'{count} simplex grid points: minimum {smallest:.12f} (numerical)')
    rng=random.Random(20261202)
    for _ in range(2000):
        xyz=[rng.random()*5 for _ in range(3)]
        L=rng.random()*10+.001
        pairs=[xyz[0]+xyz[1],xyz[1]+xyz[2],xyz[2]+xyz[0]]
        criterion=max(pairs)<=L and sum(sqrt(1-v/L) for v in pairs)>=1
        assert criterion==(omega(*xyz)<=L)
    print('2000 numerical sublevel-test comparisons passed')
    x4=(11-sqrt(101))/2;x5=(33-sqrt(89))/50
    assert isclose(1+5*x4/4,omega(1,1-x4,1-x4))
    assert isclose(1+17*x5/8,omega(1,1,1-x5))
    print(f'weighted sparse exponent K4={1+5*x4/4:.12f}; K5={1+17*x5/8:.12f}')

# Dual-number ring, reverse-mode differentiation of a scalar circuit.
def add(a,b): return a[0]+b[0],a[1]+b[1]
def mul(a,b): return a[0]*b[0],a[0]*b[1]+a[1]*b[0]
class Tape:
    def __init__(self,weights,direction):
        self.keys=tuple(sorted(weights)); self.values=[];self.ops=[]
        self.vars={key:self.leaf((weights[key],direction[key])) for key in self.keys}
        self.zero=self.leaf((0,0));self.one=self.leaf((1,0))
    def leaf(self,v):
        self.values.append(v);self.ops.append(None);return len(self.values)-1
    def op(self,op,a,b):
        v=(add if op=='+' else mul)(self.values[a],self.values[b])
        self.values.append(v);self.ops.append((op,a,b));return len(self.values)-1
    def plus(self,a,b):return self.op('+',a,b)
    def times(self,a,b):return self.op('*',a,b)
    def product(self,keys):
        result=self.one
        for key in keys: result=self.times(result,self.vars[key])
        return result
    def back(self,out):
        adj=[(0,0)]*len(self.values);adj[out]=(1,0)
        for i in range(len(adj)-1,-1,-1):
            if self.ops[i] is None:continue
            op,a,b=self.ops[i]
            if op=='+': da=db=adj[i]
            else: da=mul(adj[i],self.values[b]);db=mul(adj[i],self.values[a])
            adj[a]=add(adj[a],da);adj[b]=add(adj[b],db)
        return self.values[out][0],{e:adj[i][0] for e,i in self.vars.items()},{e:adj[i][1] for e,i in self.vars.items()}

def edge(u,v):return tuple(sorted((u,v)))
def trace_groups(tape,verts,shape,root=None):
    edges=tape.vars
    groups=[];factors=[]
    for size in shape:
        gs=[g for g in combinations(sorted(verts),size)
            if all(e in edges for e in combinations(g,2))]
        groups.append(gs)
        factors.append([tape.product(list(combinations(g,2))+
                                     ([] if root is None else [edge(root,v) for v in g])) for g in gs])
    # Pairwise compatibility; ordering refers to group position, not matrix direction.
    def mat(i,j):
        out=[]
        for ix,a in enumerate(groups[i]):
            row=[]
            for b in groups[j]:
                ordered=(max(a)<min(b)) if i<j else (max(b)<min(a))
                cross=[edge(u,v) for u in a for v in b]
                if not ordered or not all(e in edges for e in cross):row.append(None)
                else:row.append(tape.times(factors[i][ix],tape.product(cross)))
            out.append(row)
        return out
    X,Y,Z=mat(0,1),mat(1,2),mat(2,0)
    total=tape.zero
    # Naive contraction: skipping only structurally impossible entries.
    for i in range(len(groups[0])):
        for j in range(len(groups[1])):
            if X[i][j] is None:continue
            for k in range(len(groups[2])):
                if Y[j][k] is not None and Z[k][i] is not None:
                    total=tape.plus(total,tape.times(tape.times(X[i][j],Y[j][k]),Z[k][i]))
    return total

def weighted(n,weights,direction,k,D):
    t=Tape(weights,direction);active=set(range(n));total=t.zero
    nb=[{v for v in range(n) if v!=u and edge(u,v) in weights} for u in range(n)]
    for u in range(n):
        if len(nb[u])<=D:
            total=t.plus(total,trace_groups(t,nb[u]&active,(1,1,1) if k==4 else (2,1,1),u))
            active.remove(u)
    total=t.plus(total,trace_groups(t,active,(2,1,1) if k==4 else (2,2,1)))
    return t.back(total)

def brute(n,weights,direction,k):
    v=0;g={e:0 for e in weights};hv=dict(g)
    for s in combinations(range(n),k):
        es=list(combinations(s,2))
        if not all(e in weights for e in es):continue
        v+=prod(weights[e] for e in es)
        for e in es:
            g[e]+=prod(weights[f] for f in es if f!=e)
            hv[e]+=sum(direction[f]*prod(weights[q] for q in es if q not in (e,f)) for f in es if f!=e)
    return v,g,hv

def graph_tests():
    rng=random.Random(91);count=0
    for n in range(4,9):
        for trial in range(9):
            prob=[0.,1.,.35,.65,.9][trial%5]
            weights={e:rng.randrange(-3,4) for e in combinations(range(n),2) if rng.random()<prob}
            v={e:rng.randrange(-2,3) for e in weights}
            for k in (4,5):
                expected=brute(n,weights,v,k)
                for D in (0,n//2,n):
                    assert weighted(n,weights,v,k,D)==expected,(n,trial,k,D)
                    count+=1
    print(f'{count} exact signed weighted count, gradient, Hessian-vector comparisons passed')

if __name__=='__main__':
    exponent_tests();graph_tests();print('All finite regression checks passed.')
