#!/usr/bin/env python3
"""Exact finite checks of the reductions, not of the imported exponent."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import random, json
import sympy as sp
R = random.Random(20261202)
OUT=Path(__file__).resolve().parents[1]/'verification'
OUT.mkdir(exist_ok=True)
N={key:0 for key in ('parameter_pairs','gadget_cases','inverse_entries','resistances','diagonal_mixed_coefficients','packed_product_cases','separator_inverse_cases','boundary_recycling_cases','boundary_nodes','tree_formula_cases','phase_rational_checks')}
max_boundary_ratio=F(0)

def adjlist(n,E):
    A=[set() for _ in range(n)]
    for i,j in E:A[i].add(j);A[j].add(i)
    return A

def components(A,U):
    U=set(U);out=[]
    while U:
        v=min(U);U.remove(v);C={v};todo=[v]
        while todo:
            for w in sorted(A[todo.pop()]&U):U.remove(w);C.add(w);todo.append(w)
        out.append(C)
    return out

def centroid(bags,te,mass):
    A=adjlist(len(bags),te);weights=[0]*len(bags)
    for v in mass:weights[next(j for j,B in enumerate(bags) if v in B)]+=1
    for j in range(len(bags)):
        if all(2*sum(weights[i] for i in c)<=len(mass) for c in components(A,set(range(len(bags)))-{j})):return j
    raise AssertionError('centroid absent')

def ex(M,U,V):return M.extract(sorted(U),sorted(V))

def check_decomp(A,bags,te,U,K):
    assert max(map(len,bags))<=K
    T=adjlist(len(bags),te);assert len(te)==len(bags)-1 and len(components(T,range(len(bags))))==1
    for v in U:
        pos={i for i,B in enumerate(bags) if v in B}
        assert pos and len(components(T,pos))==1
        for w in A[v]&U:assert any({v,w}<=B for B in bags)

def random_ktree(n,k):
    bags=[set(range(k+1))];te=[];E=set(combinations(range(k+1),2))
    for v in range(k+1,n):
        j=R.randrange(len(bags));old=set(R.sample(sorted(bags[j]),k));bags.append(old|{v});te.append((j,len(bags)-1))
        chosen=[u for u in sorted(old) if R.random()>.25] or [min(old)]
        E.update((u,v) for u in chosen)
    return sorted(E),bags,te

def lap(n,E,theta,zeta):
    M=sp.eye(n)*zeta;weights={e:sp.Rational(R.randint(1,6),R.randint(1,3)) for e in E}
    for (i,j),w in weights.items():
        w*=theta;M[i,i]+=w;M[j,j]+=w;M[i,j]-=w;M[j,i]-=w
    return M,weights

def full_inverse(M,A,bags,te,U,K):
    U=set(U)
    if len(U)<=K:return ex(M,U,U).inv()
    S=bags[centroid(bags,te,U)]&U;cs=components(A,U-S)
    assert len(S)<=K and all(2*len(c)<=len(U) for c in cs)
    I=[v for c in cs for v in sorted(c)];J=sorted(S)
    if not I:return ex(M,U,U).inv()
    P=sp.diag(*(full_inverse(M,A,bags,te,c,K) for c in cs))
    if J:
        B=M.extract(I,J);W=P*B;D=(M.extract(J,J)-B.T*W).inv();Q=W*D
        Q0=(P+Q*W.T).row_join(-Q).col_join((-Q.T).row_join(D))
    else:Q0=P
    pos=[(I+J).index(v) for v in sorted(U)]
    return Q0.extract(pos,pos)

def group(cs,mass):
    m=len(mass);total=sum(len(c&mass) for c in cs)
    if 4*total<=3*m:return [0]*len(cs)
    a=0;j=0
    while 4*a<m:a+=len(cs[j]&mass);j+=1
    assert 4*a<=3*m and 4*(total-a)<=3*m
    return [int(i>=j) for i in range(len(cs))]

def recycle(M,A,bags,te,U,C,K,stats):
    global max_boundary_ratio
    U=set(U);C=set(C);csort=sorted(C);stats[0]+=1;N['boundary_nodes']+=1
    assert not U&C and len(C)<=8*K and all(A[v]-U<=C for v in U)
    max_boundary_ratio=max(max_boundary_ratio,F(len(C),K))
    if len(U)<=K:
        P=ex(M,U,U);Q=ex(M,U,C);det=P.det();corr=-Q.T*P.inv()*Q
    else:
        stats[1]+=1;S=bags[centroid(bags,te,U)]&(U|C)
        if C:S=S|(bags[centroid(bags,te,C)]&(U|C))
        cs=components(A,(U|C)-S);assert len(S)<=2*K
        assert all(2*len(c&U)<=len(U) and 2*len(c&C)<=len(C) for c in cs)
        groups={}
        for j,c in enumerate(cs):groups.setdefault((group(cs,U)[j],group(cs,C)[j]),set()).update(c)
        assert len(groups)<=4
        D=sorted(U&S);loc=D+csort;idx={v:i for i,v in enumerate(loc)};acc=sp.zeros(len(loc));det=sp.Integer(1)
        for G in groups.values():
            ui=U&G;ci=(C&G)|S;assert 4*len(ui)<=3*len(U) and 4*len(C&G)<=3*len(C)
            if not ui:continue
            assert ci<=set(loc)
            d,Fc=recycle(M,A,bags,te,ui,ci,K,stats);det*=d;pos=[idx[v] for v in sorted(ci)]
            for a,i in enumerate(pos):
                for b,j in enumerate(pos):acc[i,j]+=Fc[a,b]
        a=list(range(len(D)));b=list(range(len(D),len(loc)))
        corr=acc.extract(b,b)
        if D:
            P=M.extract(D,D)+acc.extract(a,a);Q=M.extract(D,csort)+acc.extract(a,b)
            det*=P.det();corr-=Q.T*P.inv()*Q
    P0=ex(M,U,U);Q0=ex(M,U,C)
    assert det==P0.det() and corr==-Q0.T*P0.inv()*Q0
    return det,corr

# Four-coefficient jet ring, with independent Gaussian-Jordan inversion.
class Jet:
    __slots__=('v',)
    def __init__(self,a=0,t=0,u=0,tu=0):self.v=tuple(map(F,(a,t,u,tu)))
    def __add__(self,o):return Jet(*(a+b for a,b in zip(self.v,o.v)))
    def __neg__(self):return Jet(*(-a for a in self.v))
    def __sub__(self,o):return self+-o
    def __mul__(self,o):
        a,b,c,d=self.v;e,f,g,h=o.v
        return Jet(a*e,a*f+b*e,a*g+c*e,a*h+b*g+c*f+d*e)
    def __truediv__(self,o):
        a,b,c,d=self.v;e,f,g,h=o.v;assert e
        q=a/e;r=(b-q*f)/e;s=(c-q*g)/e;z=(d-q*h-r*g-s*f)/e
        return Jet(q,r,s,z)

def jet_inv(M):
    n=len(M);T=[row[:]+[Jet(i==j) for j in range(n)] for i,row in enumerate(M)]
    for i in range(n):
        p=T[i][i];assert p.v[0]>0;T[i]=[x/p for x in T[i]]
        for j in range(n):
            if j==i:continue
            a=T[j][i]
            if any(a.v):T[j]=[x-a*y for x,y in zip(T[j],T[i])]
    assert all(T[i][j].v==Jet(i==j).v for i in range(n) for j in range(n))
    return [r[n:] for r in T]

def gadget(d,b,h,grounded):
    n=4*d+2*b+h;theta=F(1) if grounded else F(1,7*n);zeta=int(not grounded)
    U=[(2*i,2*i+1) for i in range(d)];V=[(2*d+2*j,2*d+2*j+1) for j in range(b)];W=[(2*d+2*b+2*i,2*d+2*b+2*i+1) for i in range(d)]
    extra=list(range(4*d+2*b,n));root=extra[-1]
    X=[[F(R.randint(-4,4),R.randint(1,3)) for j in range(b)] for i in range(d)]
    Y=[[F(R.randint(-4,4),R.randint(1,3)) for i in range(d)] for j in range(b)]
    M=[[Jet(zeta if i==j else 0) for j in range(n)] for i in range(n)];E=[]
    def edge(i,j,w):
        E.append(tuple(sorted((i,j))));w=w*Jet(theta);M[i][i]=M[i][i]+w;M[j][j]=M[j][j]+w;M[i][j]=M[i][j]-w;M[j][i]=M[j][i]-w
    for i,p in enumerate(U):
        for j,q in enumerate(V):
            nu=zeta+theta*(4*d+(h if j==0 else 0))
            for a,x in enumerate(p):
                for c,y in enumerate(q):edge(x,y,Jet(1,(-1)**(a+c)*X[i][j]*nu/2))
    for j,p in enumerate(V):
        for i,q in enumerate(W):
            for a,x in enumerate(p):
                for c,y in enumerate(q):edge(x,y,Jet(1,0,(-1)**(a+c)*Y[j][i]/2))
    for i in extra:
        for j in V[0]:edge(i,j,Jet(1))
    assert len(set(E))==len(E);A=adjlist(n,E);central={v for p in V for v in p};bags=[central|{v} for v in sorted(set(range(n))-central)]
    check_decomp(A,bags,[(i,i+1) for i in range(len(bags)-1)],set(range(n)),2*b+1)
    assert all(M[i][i].v[1:]==(0,0,0) for i in range(n))
    if grounded:M=[r[:root] for r in M[:root]]
    I=jet_inv(M);lam=zeta+2*b*theta
    for i,p in enumerate(U):
        for j,q in enumerate(W):
            xy=sum(X[i][l]*Y[l][j] for l in range(b));a=p[0];c=q[0]
            assert I[a][c].v[3]==theta**2*xy/(2*lam**2);N['inverse_entries']+=1
            if grounded:
                assert (I[a][a]-I[a][c]-I[c][a]+I[c][c]).v[3]==-theta**2*xy/lam**2;N['resistances']+=1
    for i in range(len(M)):assert I[i][i].v[3]==0;N['diagonal_mixed_coefficients']+=1
    N['gadget_cases']+=1

def packing():
    K=R.randint(1,5);spec=[(R.randint(1,6),R.randint(1,K)) for _ in range(R.randint(1,4))]
    def rand(r,c):return sp.Matrix(r,c,[R.randint(-3,3) for _ in range(r*c)])
    B=[rand(r,s) for r,s in spec];P=[rand(r,r) for r,s in spec];J=[rand(s,s) for r,s in spec]
    right=lambda A:A.row_join(sp.zeros(A.rows,K-A.cols))
    bottom=lambda A:A.col_join(sp.zeros(K-A.rows,A.cols))
    W=sp.diag(*P)*sp.Matrix.vstack(*(right(x) for x in B));BW=sp.diag(*(x.T for x in B))*W
    E=W*sp.Matrix.hstack(*(bottom(x) for x in J));p=q=0;es=[]
    for (r,s),A,B0,J0 in zip(spec,P,B,J):
        W0=A*B0;E0=W0*J0;assert W[p:p+r,:s]==W0 and BW[q:q+s,:s]==B0.T*W0 and E[p:p+r,q:q+s]==E0
        es.append(right(E0));p+=r;q+=s
    Z=sp.Matrix.vstack(*es)*W.T;p=0
    for (r,s),A,B0,J0 in zip(spec,P,B,J):
        W0=A*B0;assert Z[p:p+r,p:p+r]==W0*J0*W0.T;p+=r
    N['packed_product_cases']+=1

def tree_formula(M,weights,A,root):
    paths={root:set()};todo=[root]
    while todo:
        v=todo.pop()
        for w in A[v]:
            if w not in paths:paths[w]=paths[v]|{tuple(sorted((v,w)))};todo.append(w)
    U=sorted(set(range(len(A)))-{root});I=ex(M,U,U).inv()
    for i,v in enumerate(U):
        for j,w in enumerate(U):assert I[i,j]==sum(1/weights[e] for e in paths[v]&paths[w])
    N['tree_formula_cases']+=1

for n in range(16,151):
    for k in range(2,n):
        b=min(k//2,n//8);d=(n-2*b-1)//4;h=n-4*d-2*b
        assert 1<=h<=4 and 2*b<=k and 32*d>=n and 32*b>=k and b<=d;N['parameter_pairs']+=1
for d,b,h in [(1,1,1),(2,1,2),(2,2,1),(3,2,3),(2,1,4),(3,1,1)]:
    for ground in (False,True):gadget(d,b,h,ground)
for _ in range(30):packing()
for k in range(1,6):
    for n in (k+1,k+8,k+15,k+22):
        E,bags,te=random_ktree(n,k);A=adjlist(n,E);check_decomp(A,bags,te,set(range(n)),k+1)
        for ground in (False,True):
            M,w=lap(n,E,sp.Integer(1) if ground else sp.Rational(1,13),int(not ground));U=set(range(n))
            if ground:U.remove(n-1)
            AA=[a&U for a in A];assert full_inverse(M,AA,bags,te,U,k+1)==ex(M,U,U).inv();N['separator_inverse_cases']+=1
            stats=[0,0];det,corr=recycle(M,AA,bags,te,U,set(),k+1,stats)
            assert corr.shape==(0,0) and stats[1]*(k+1)<=4*len(U) and stats[0]<=20*len(U)/(k+1)+1
            N['boundary_recycling_cases']+=1
            if ground and k==1:tree_formula(M,w,A,n-1)
for q in range(1,101):
    for p in range(q+1):
        a=F(p,q);f=F(2) if a<=F(1,2) else 1+a+1/(4*a);g=1+5*a/4
        assert f>=g and f>=2
        if a>F(1,2):assert f-2==(2*a-1)**2/(4*a) and f-g==(1/a-a)/4
        N['phase_rational_checks']+=1
report={'status':'PASS','seed':20261202,'checks':N,'max_observed_boundary_over_K':str(max_boundary_ratio),'scope':'Exact finite reference identities only; not a check of the imported exponent or a fast-algorithm benchmark.'}
print(json.dumps(report,indent=2));(OUT/'checks.json').write_text(json.dumps(report,indent=2)+'\n')
