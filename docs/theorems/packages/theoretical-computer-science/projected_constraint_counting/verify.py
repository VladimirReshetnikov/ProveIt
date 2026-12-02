#!/usr/bin/env python3
"""Finite checks of the new reductions. Not an implementation of AF-E01 or IKOS.
Uses only the Python standard library. All tests are deterministic.
"""
from fractions import Fraction as F
from itertools import product, combinations, permutations
from math import comb, factorial
from functools import lru_cache
import random


def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]

def scale(a,c): return [c*x for x in a]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def power(a,n):
    v=[1]
    for _ in range(n): v=mul(v,a)
    return v

def ev(a,x):
    v=0
    for c in reversed(a): v=v*x+c
    return v

def projector(q,s,truth):
    u=[0]
    for a in range(q):
        if truth[a]: u=add(u,add([1],scale(power([-a,1],q-1),-1)))
    u=[v%q for v in u]
    p=[0]
    for j in range(s,2*s):
        p=add(p,scale(mul(power(u,j),power(add([1],scale(u,-1)),2*s-1-j)),comb(2*s-1,j)))
    m=q**s
    return [v%m for v in add([1],scale(p,-1))],[v%m for v in p]

class CNF:
    def __init__(self): self.n=0; self.cs=[]
    def var(self): self.n+=1; return self.n
    def clause(self,*lits): self.cs.append(tuple(lits))
    def pin(self,v,val): self.clause(v if val else -v)
    def gate(self,ins,fn):
        z=self.var()
        for vals in product((0,1),repeat=len(ins)):
            self.clause(*[(-v if a else v) for v,a in zip(ins,vals)],z if fn(*vals) else -z)
        return z
    def onehot(self,vs):
        for v,w in combinations(vs,2):self.clause(-v,-w)
        z=vs[0]
        for v in vs[1:]:z=self.gate([z,v],lambda a,b:a or b)
        self.pin(z,1)
    def polynomial(self,u,b,t,local,coeffs):
        """local clauses use signed positions in concatenation u+y."""
        d=max(map(len,coeffs))-1
        coeffs=[list(v)+[0]*(d+1-len(v)) for v in coeffs]
        e=[self.var() for _ in range(d+1)]; self.onehot(e)
        r={}
        if d:
            r[d]=e[d]
            for i in range(d-1,0,-1):r[i]=self.gate([e[i],r[i+1]],lambda a,b:a or b)
        for i in range(1,d+1):
            y=[self.var() for _ in range(t)]; vs=u+y
            for cl in local:self.clause(-r[i],*[vs[abs(l)-1]*(1 if l>0 else -1) for l in cl])
            for v in y:self.clause(r[i],-v)
        H=max(1,max(abs(x).bit_length() for p in coeffs for x in p))+1
        T=[self.var() for _ in range(H)]; sign=self.var()
        for bb in (0,1):
            for j,c in enumerate(coeffs[bb]):
                guard=(b if bb==0 else -b,-e[j])
                for i,v in enumerate(T):self.clause(*guard,v if (abs(c)>>i)&1 else -v)
                self.clause(*guard,sign if c<0 else -sign)
        w=[self.var() for _ in range(H)]
        lt=self.var(); self.pin(lt,0)
        # Process from low to high; a more significant unequal bit overrides.
        for a,bv in zip(w,T):
            smaller=self.gate([a,bv],lambda x,y:x<y)
            equal=self.gate([a,bv],lambda x,y:x==y)
            keep=self.gate([equal,lt],lambda x,y:x and y)
            lt=self.gate([smaller,keep],lambda x,y:x or y)
        self.pin(lt,1)
        return sign
    def dimacs(self): return f'p cnf {self.n} {len(self.cs)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in self.cs)

def exact_count(n,clauses,pins=()):
    cs=tuple(tuple(c) for c in clauses)+tuple((p,) for p in pins)
    @lru_cache(None)
    def rec(cs,unassigned):
        if any(not c for c in cs):return 0
        if not cs:return 1<<unassigned
        units=[c[0] for c in cs if len(c)==1]
        if units:
            l=units[0]
            return rec(tuple(tuple(x for x in c if x!=-l) for c in cs if l not in c),unassigned-1)
        l=min(cs,key=len)[0]
        return sum(rec(tuple(tuple(x for x in c if x!=-s) for c in cs if s not in c),unassigned-1) for s in (l,-l))
    return rec(cs,n)


def polynomial_tests():
    tests=0
    for q in (2,3,5,7):
        # all truth tables for q <= 5, a representative set for q=7
        truths=list(product((0,1),repeat=q)) if q<=5 else [tuple(int(x in (1,4,6)) for x in range(q)),(0,)*q,(1,)*q]
        for s in range(1,5):
            for truth in truths:
                p0,p1=projector(q,s,truth)
                for a in range(-2*q,3*q+1):
                    assert ev(p1,a)%q**s==truth[a%q]
                    assert ev(p0,a)%q**s==1-truth[a%q]
                    tests+=1
    for p in (2,3,5):
        for r in range(7):
            a=[1];D=p**(r*(r+1)//2)
            for j in range(r+1):a=mul(a,[p**j,-1])
            assert ev(a,0)==D
            for j in range(r+1):assert ev(a,p**j)==0
            tests+=r+2
    print(f'Polynomial congruences and exact affine identities: {tests} passed')


def cnf_tests():
    # F(u,y) = (u or y), giving counts 1 and 2 respectively.
    cases=[projector(2,1,[0,1]),projector(3,1,[0,1,1]),projector(2,2,[0,1]),([3,-1],[0,2,-1])]
    tests=0
    for coeffs in cases:
        c=CNF();u=c.var();b=c.var();sign=c.polynomial([u],b,1,[(1,2)],coeffs)
        for uu,bb in product((0,1),repeat=2):
            pins=[u if uu else -u,b if bb else -b]
            s=exact_count(c.n,c.cs,pins+[-sign])-exact_count(c.n,c.cs,pins+[sign])
            assert s==ev(coeffs[bb],1+uu),(s,coeffs,uu,bb)
            tests+=1
    # A genuinely composed circuit: b1 = parity(1+u), b2 = parity(1+b1).
    # Require b2=1; exactly one primary assignment accepted.
    c=CNF();u=c.var();b1=c.var();b2=c.var();p=projector(2,1,[0,1])
    z1=c.polynomial([u],b1,1,[(1,2)],p);z2=c.polynomial([b1],b2,1,[(1,2)],p)
    c.pin(b2,1);c.pin(z1,0);c.pin(z2,0)
    assert exact_count(c.n,c.cs)%2==1
    with open('example_modular_gate.cnf','w') as f:f.write(c.dimacs())
    print(f'CNF compiler signed counts: {tests} passed; composed example modulo 2 passed')


def comps(S,edges):
    unseen=set(S);out=[]
    while unseen:
        v=min(unseen);unseen.remove(v);K={v};todo=[v]
        while todo:
            a=todo.pop()
            for u,w,_ in edges:
                b=w if u==a else u if w==a else None
                if b in unseen:unseen.remove(b);K.add(b);todo.append(b)
        out.append(sorted(K))
    return out

def valid_labels(K,edges,lists,D):
    out=[]
    for x in product(range(D),repeat=len(K)):
        a=dict(zip(K,x))
        if all(a[v] in lists[v] for v in K) and all(a[w]==p[a[u]] for u,w,p in edges if u in a and w in a):out.append(x)
    return out

def Q(h,T,D):
    J=factorial(D)
    return sum((factorial(h)//factorial(h-j))*((J*J//factorial(j))*T*T if j%2 else (J//factorial(j))*T) for j in range(1,h+1))

def palette(S,edges,lists,D,T):
    out=1
    for K in comps(S,edges):out*=Q(len(valid_labels(K,edges,lists,D)),T,D)
    return out

def root_tuple_signed(K,edges,lists,D):
    # Explicit local sorted tuple constraint at the least vertex; transport coordinatewise.
    # Enumerate states, independently of the computed feasible-root count.
    total=0
    for j in range(1,D+1):
        local=list(permutations(range(D),j));roots=list(combinations(range(D),j))
        for vals in product(roots,*([local]*(len(K)-1))):
            a=dict(zip(K,vals))
            if not all(set(a[v])<=lists[v] for v in K):continue
            if all(tuple(p[x] for x in a[u])==a[w] for u,w,p in edges if u in a and w in a):total+=(-1)**(j+1)
    return total

def path_root(v,S,edges,t):
    if v not in S:return False
    E={(u,w) for u,w,_ in edges}|{(w,u) for u,w,_ in edges}
    def bad(path):
        if len(path)>1 and path[-1]<v:return True
        if len(path)==t-1:return False
        return any(bad(path+[w]) for w in S if w not in path and (path[-1],w) in E)
    return not bad([v])

def pfree(n,edges,t):
    E={frozenset((u,v)) for u,v,_ in edges}
    return not any(all((frozenset((a[i],a[j])) in E)==(j==i+1) for i in range(t) for j in range(i+1,t)) for a in permutations(range(n),t))

def interpolate(xs,ys,z):
    total=F(0)
    for i,x in enumerate(xs):
        v=F(ys[i])
        for j,y in enumerate(xs):
            if i!=j:v*=F(z-y,x-y)
        total+=v
    return total

def graph_tests():
    rng=random.Random(662026); count=0; root_checks=0; joint=0;tuple_tests=0
    graphs=[]
    # All unsigned graph shapes on four vertices, with independent random permutations and lists.
    for flags in product((0,1),repeat=6):
        edges=[(u,v,rng.choice([(0,1),(1,0)])) for (u,v),flag in zip(combinations(range(4),2),flags) if flag]
        lists=[{a for a in range(2) if rng.random()<0.8} for _ in range(4)]
        graphs.append((4,2,edges,lists))
    for _ in range(20):
        n=3;D=3; ps=list(permutations(range(D)))
        edges=[(u,v,rng.choice(ps)) for u,v in combinations(range(n),2) if rng.random()<0.8]
        lists=[{a for a in range(D) if rng.random()<0.85} for _ in range(n)]
        graphs.append((n,D,edges,lists))
    # Triangle with swap monodromy, no feasible singleton label, invariant unordered set.
    graphs.append((3,2,[(0,1,(1,0)),(1,2,(1,0)),(0,2,(1,0))],[{0,1}]*3))
    for n,D,edges,lists in graphs:
        allS=[set(v for v,b in enumerate(bits) if b) for bits in product((0,1),repeat=n)]
        def conn(S):return len(comps(S,edges))==1
        def feasible(S):return bool(valid_labels(sorted(S),edges,lists,D))
        def connpoly(S,T):
            c=len(comps(S,edges)); return (factorial(D)*T+1)**(c-1) if c else 0
        expected=0
        for S in allS:
            a=feasible(S); b=conn(S); d=conn(set(range(n))-S)
            expected+=(a and not b) or (not a and d)
            assert palette(S,edges,lists,D,F(-1,factorial(D)))==int(a)
            # Count labels mod prime 5: D=2,3.
            assert bool(len(valid_labels(sorted(S),edges,lists,D))%5)==a
            count+=1
            if pfree(n,edges,4):
                roots={K[0] for K in comps(S,edges)}
                assert {v for v in range(n) if path_root(v,S,edges,4)}==roots
                root_checks+=1
            for K in comps(S,edges):
                assert root_tuple_signed(K,edges,lists,D)==int(bool(valid_labels(K,edges,lists,D)))
                tuple_tests+=1
        # Joint signed composition: acceptance as a Boolean formula of three gate outputs.
        # Crude degree upper bound 2n + n + n = 4n.
        def agg(T):
            ans=0
            for S in allS:
                vals=[palette(S,edges,lists,D,T),connpoly(S,T),connpoly(set(range(n))-S,T)]
                for a,b,d in product((0,1),repeat=3):
                    if (a and not b) or (not a and d):
                        ans+=(vals[0] if a else 1-vals[0])*(vals[1] if b else 1-vals[1])*(vals[2] if d else 1-vals[2])
            return ans
        xs=list(range(1,4*n+2));ys=[agg(T) for T in xs]
        assert interpolate(xs,ys,F(-1,factorial(D)))==expected
        joint+=1
    print(f'Graph selections: {count}; canonical-root checks: {root_checks}; explicit sorted tuple checks: {tuple_tests}; joint polynomial interpolations: {joint} passed')

if __name__=='__main__':
    polynomial_tests();cnf_tests();graph_tests();print('ALL FINITE CHECKS PASSED')
