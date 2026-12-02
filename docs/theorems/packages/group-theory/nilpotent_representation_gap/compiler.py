#!/usr/bin/env python3
"""Compile sparse polynomial JSON to a torsion-free class-two group presentation.
See README.md for the presentation convention. No rational/integer solver used."""
import argparse,json,math
from fractions import Fraction
from itertools import combinations_with_replacement
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp
from sympy.solvers.diophantine.diophantine import sum_of_four_squares

class Circuit:
    def __init__(self,n):
        self.labels=[f'x{i+1}' for i in range(n)]+['s']; self.n=n; self.gates=[]; self.constants={}
    def gate(self,op,*a):
        if op=='const' and a[0] in self.constants: return self.constants[a[0]]
        k=len(self.labels); self.labels.append(f'g{k}'); self.gates.append((k,op,a))
        if op=='const': self.constants[a[0]]=k
        return k
    def c(self,c): return self.gate('const',c)
    def add(self,a,b): return self.gate('add',a,b)
    def mul(self,a,b): return self.gate('mul',a,b)
    def power(self,a,k):
        r=self.c(1)
        while k:
            if k&1: r=self.mul(r,a)
            k//=2
            if k: a=self.mul(a,a)
        return r
    def eval(self,inputs):
        assert len(inputs)==self.n+1
        v=list(inputs)
        for k,op,a in self.gates:
            assert k==len(v)
            v.append(a[0] if op=='const' else v[a[0]]+v[a[1]] if op=='add' else v[a[0]]*v[a[1]])
        return v

def circuit(poly,mode):
    n=poly['n']; assert type(n) is int and n>=0
    C=Circuit(n); f=C.c(0)
    for coef,es in poly['terms']:
        assert type(coef) is int and len(es)==n and all(type(e) is int and e>=0 for e in es)
        if not coef: continue
        r=C.c(coef)
        for i,e in enumerate(es):
            if e: r=C.mul(r,C.power(i,e))
        f=C.add(f,r)
    s=n; s2=C.mul(s,s); s3=C.mul(s2,s); ns=C.mul(C.c(-1),s)
    g=C.mul(C.add(C.add(s3,ns),C.c(-1)),C.add(C.add(s2,ns),C.c(6)))
    if mode=='marked': g=C.mul(g,C.add(C.mul(C.c(2),s),C.c(-1)))
    return C,[C.mul(g,f),C.mul(s,g)]

def row(terms):
    r={}
    for coef,i,j in terms:
        k=tuple(sorted((i,j))); r[k]=r.get(k,0)+coef
    return {k:v for k,v in r.items() if v}

def system(poly,mode):
    C,out=circuit(poly,mode); scale=1 if mode=='compact' else 0; off=scale+1
    labels=['h']+(['t'] if mode=='compact' else [])+C.labels; rows=[]
    for k,op,a in C.gates:
        z=k+off
        if op=='const': terms=[(1,z,scale),(-a[0],scale,scale)]
        elif op=='add': terms=[(1,z,scale),(-1,a[0]+off,scale),(-1,a[1]+off,scale)]
        else: terms=[(1,z,scale),(-1,a[0]+off,a[1]+off)]
        rows.append(row(terms))
    for k in out: rows.append(row([(1,k+off,scale)]))
    if mode=='compact':
        u=list(range(len(labels),len(labels)+4)); labels += [f'u{i}' for i in range(4)]
        a=len(labels); labels+=['a']; w=list(range(len(labels),len(labels)+4)); labels += [f'w{i}' for i in range(4)]
        rows.append(row([(1,0,1)]+[(-1,i,i) for i in list(range(off,off+len(C.labels)))+u]))
        rows.append(row([(1,0,1),(1,a,a),(-2,0,0)]))
        rows.append(row([(1,i,i) for i in range(1,len(labels))]+[(-9,0,0)]))
    return C,out,labels,rows

def sparse(r): return [[i,j,int(v)] for (i,j),v in sorted(r.items()) if v]
def outer(v): return [[a*b for b in v] for a in v]
def check(M,rows,mod=None):
    for r in rows:
        x=sum(v*M[i][j] for (i,j),v in r.items())
        assert (x==0 if mod is None else x%mod==0),(r,x,mod)

def saturate(rows,N):
    pairs=list(combinations_with_replacement(range(N),2)); m=len(pairs)
    # Only used coordinates are needed for saturation; unused coordinates remain free.
    used=sorted(set().union(*(set(r) for r in rows))); k=len(used)
    R=DomainMatrix([[ZZ(r.get(p,0)) for p in used] for r in rows],(len(rows),k),ZZ)
    D,S,T=smith_normal_decomp(R); assert S*R*T==D
    diag=[int(D[i,i].element) for i in range(min(D.shape))]; rank=sum(x!=0 for x in diag)
    assert all(x!=0 for x in diag[:rank]) and all(x==0 for x in diag[rank:])
    sr=(S*R).to_list(); sat=[]
    for i,d in enumerate(diag[:rank]):
        assert all(x%d==0 for x in sr[i]); sat.append({p:int(x//d) for p,x in zip(used,sr[i]) if x})
    # Row vectors multiply T; trailing columns give quotient map on used coords.
    qmap={p:[[j,int(x)] for j,x in enumerate(tr[rank:]) if x] for p,tr in zip(used,T.to_list())}
    r=k-rank
    for p in pairs:
        if p not in qmap: qmap[p]=[[r,1]]; r+=1
    for rel in sat:
        acc=[0]*r
        for p,c in rel.items():
            for j,v in qmap[p]: acc[j]+=c*v
        assert not any(acc)
    return sat,[abs(d) for d in diag[:rank]],r,qmap

def compile_group(poly,mode):
    C,out,labels,rows=system(poly,mode); sat,diag,r,qmap=saturate(rows,len(labels))
    obj={'mode':mode,'input':poly,'labels':labels,'original_relations':[sparse(x) for x in rows],
         'saturated_relations':[sparse(x) for x in sat],'smith_invariants':diag,'central_rank':r,
         'bracket_table':[[i,j,qmap[i,j]] for i,j in sorted(qmap)]}
    return obj,(C,out,labels,rows,sat)

def fixed_rank2(labels):
    v=[0]*len(labels); v[0]=1
    for i,x in enumerate((2,1,1,1)): v[labels.index(f'w{i}')]=x
    a=labels.index('a'); e=[0]*len(labels); e[a]=1
    M=[[v[i]*v[j]+2*e[i]*e[j] for j in range(len(v))] for i in range(len(v))]
    return v,e,M

def rational_lift(C,out,labels,inputs):
    b=list(map(Fraction,C.eval(inputs+[0]))); assert all(b[k]==0 for k in out)
    norm=sum(x*x for x in b); p,q=1,1
    while Fraction(1,q*q)*norm>=1 or q==1: p,q=3*p+4*q,2*p+3*q
    a=Fraction(p,q); t=2-a*a; assert t==Fraction(1,q*q)
    def fs(r):
        assert r>=0
        return [Fraction(v,r.denominator) for v in sum_of_four_squares(r.numerator*r.denominator)]
    v=[Fraction(1),t]+[t*x for x in b]+fs(t-t*t*norm)+[a]+fs(7-t*t)
    assert len(v)==len(labels); return v

def selector_prime_power(p,k):
    h=lambda x:x**3-x-1; dh=lambda x:3*x*x-1
    j=lambda x:x*x-x+6; dj=lambda x:2*x-1
    for f,df in ((h,dh),(j,dj)):
        for r in range(p):
            if f(r)%p==0 and df(r)%p:
                m=p
                for _ in range(1,k):
                    r+=m*((-(f(r)//m)*pow(df(r),-1,p))%p); m*=p
                assert f(r)%m==0; return r
    raise AssertionError(p)

def local_lift(C,out,labels,mode,p,k):
    m=p**k; s=selector_prime_power(p,k); b=[v%m for v in C.eval([0]*C.n+[s])]
    assert all(b[i]%m==0 for i in out)
    if mode=='marked': return [1]+b
    u=sum_of_four_squares((1-sum(x*x for x in b))%m)
    return [1,1]+b+list(u)+[1,2,1,1,0]

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__); ap.add_argument('input'); ap.add_argument('output'); ap.add_argument('--mode',choices=['compact','marked'],default='compact'); a=ap.parse_args()
    with open(a.input) as f: obj,_=compile_group(json.load(f),a.mode)
    with open(a.output,'w') as f: json.dump(obj,f,indent=2)
