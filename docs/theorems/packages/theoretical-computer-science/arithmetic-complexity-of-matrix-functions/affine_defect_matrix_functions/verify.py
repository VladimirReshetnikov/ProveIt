#!/usr/bin/env python3
"""Exact finite checks for the affine-defect law. No asymptotic backend used."""
from fractions import Fraction as F
from random import Random
from itertools import combinations
import json

rng = Random(20261203)
counts = {}
def check(test, condition):
    assert condition, test
    counts[test] = counts.get(test, 0) + 1

def zeros(n,m): return [[F(0) for _ in range(m)] for _ in range(n)]
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def diag(a): return [[F(v) if i==j else F(0) for j in range(len(a))] for i,v in enumerate(a)]
def tr(a): return list(map(list,zip(*a)))
def add(a,b): return [[x+y for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def sc(c,a): return [[c*x for x in row] for row in a]
def mm(a,b):
    bt=tr(b)
    return [[sum((x*y for x,y in zip(row,col)),F(0)) for col in bt] for row in a]
def randmat(n,m): return [[F(rng.randrange(-3,4)) for _ in range(m)] for _ in range(n)]
def inv(a):
    n=len(a); w=[r[:]+s for r,s in zip(a,eye(n))]
    for j in range(n):
        i=next((i for i in range(j,n) if w[i][j]),None)
        if i is None:return None
        w[j],w[i]=w[i],w[j]
        c=w[j][j]; w[j]=[v/c for v in w[j]]
        for i in range(n):
            if i!=j:
                c=w[i][j]; w[i]=[x-c*y for x,y in zip(w[i],w[j])]
    return [r[n:] for r in w]

def block(a,i,j,b):
    for ii,r in enumerate(b):
        for jj,x in enumerate(r): a[i+ii][j+jj]=x

def subblock(a,i,j,p,q):return [r[j:j+q] for r in a[i:i+p]]
def skewblock(a,i,j,b):block(a,i,j,b);block(a,j,i,sc(-1,tr(b)))

# Jet algebra R[s,t]/(s^2,t^2): coefficients indexed by bit masks.
def jc(a):return [a]+[zeros(len(a),len(a[0])) for _ in range(3)]
def jadd(a,b):return [add(x,y) for x,y in zip(a,b)]
def jsc(c,a):return [sc(c,x) for x in a]
def jt(a):return [tr(x) for x in a]
def jm(a,b):
    z=[zeros(len(a[0]),len(b[0][0])) for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if not i&j:z[i|j]=add(z[i|j],mm(a[i],b[j]))
    return z

def mul_linear(p,a):
    q=[F(0)]*(len(p)+1)
    for i,c in enumerate(p): q[i]-=a*c;q[i+1]+=c
    return q

def interp(xs,ys):
    c=[F(0)]*len(xs)
    for i,x in enumerate(xs):
        p=[F(1)];d=F(1)
        for j,z in enumerate(xs):
            if i!=j:p=mul_linear(p,z);d*=x-z
        for h,v in enumerate(p):c[h]+=ys[i]*v/d
    return c

def jpoly(c,a):
    n=len(a[0]);out=jc(zeros(n,n));I=jc(eye(n))
    for x in reversed(c):out=jadd(jm(a,out),jsc(x,I))
    return out

def poly_action(c,A,T):
    Z=zeros(len(T),len(T[0]))
    for x in reversed(c):Z=add(mm(A,Z),sc(x,T))
    return Z

def rotations(n):
    Q=eye(n)
    for _ in range(2*n):
        i,j=rng.sample(range(n),2); x=F(rng.randrange(1,6),rng.randrange(1,6))
        co=(1-x*x)/(1+x*x);si=2*x/(1+x*x)
        # Apply exact rational plane rotation to rows.
        a,b=Q[i][:],Q[j][:]
        Q[i]=[co*u-si*v for u,v in zip(a,b)];Q[j]=[si*u+co*v for u,v in zip(a,b)]
    return Q

# Check the two-branch jet identity, polynomial functional calculus,
# and transport to a generic rational point on the orbit.
for trial in range(36):
    p,q=rng.randrange(1,4),rng.randrange(1,4); n=2*p+2*q+1
    a,b,c=map(F,rng.sample(range(-8,9),3));g,h,l=a*a,b*b,c*c
    extra=next(F(i) for i in range(10,20) if i not in (a,b,c))
    xs=[a,b,c,extra];ys=[g,h,l,extra**2+7]
    D=diag([a]*p+[b]*q+[c]*q+[a]*p+[extra]); E=diag([g]*p+[h]*q+[l]*q+[g]*p+[ys[-1]])
    X,Y=randmat(p,q),randmat(q,p);gamma=-(a-b)/(a-c);eta=(g-h)+gamma*(g-l)
    K,L=zeros(n,n),zeros(n,n);v=p+2*q
    skewblock(K,0,p,X);skewblock(K,0,p+q,X)
    skewblock(L,p,v,Y);skewblock(L,p+q,v,sc(gamma,Y))
    Q=[eye(n),K,L,sc(F(1,2),add(mm(K,L),mm(L,K)))];Qt=jt(Q)
    check('orthogonality of truncated exponential',jm(Q,Qt)==jc(eye(n)))
    AJ=jm(jm(Q,jc(D)),Qt);FJ=jm(jm(Q,jc(E)),Qt)
    check('all mixed input entries vanish',AJ[3]==zeros(n,n))
    expected=zeros(n,n);xy=sc(eta,mm(X,Y));block(expected,0,v,xy);block(expected,v,0,tr(xy))
    check('nonzero coefficient',eta!=0)
    check('full mixed output equals two blocks',FJ[3]==expected)
    check('input s derivative',AJ[1]==add(mm(K,D),sc(-1,mm(D,K))))
    check('input t derivative',AJ[2]==add(mm(L,D),sc(-1,mm(D,L))))
    pc=interp(xs,ys)
    check('polynomial equals spectral function in jet ring',jpoly(pc,AJ)==FJ)
    # Arbitrary conjugation is linear on each jet coefficient.
    Q0=rotations(n);Q0t=tr(Q0)
    check('exact rational rotation',mm(Q0,Q0t)==eye(n))
    AJ2=[mm(mm(Q0,V),Q0t) for V in AJ]
    FJ2=[mm(mm(Q0,V),Q0t) for V in FJ]
    check('conjugated input mixed zero',AJ2[3]==zeros(n,n))
    check('conjugated polynomial calculus',jpoly(pc,AJ2)==FJ2)
    check('conjugated output recovers product',subblock(mm(mm(Q0t,FJ2[3]),Q0),0,v,p,p)==xy)

# Weighted collinearity: compare chosen line with every possible pair.
for trial in range(1200):
    k=rng.randrange(2,10);xs=list(map(F,rng.sample(range(-20,21),k)))
    ys=[F(rng.randrange(-8,9)) for _ in xs];m=sorted([rng.randrange(1,40) for _ in xs],reverse=True)
    if trial%7==0:ys=[3*x-2 for x in xs]
    slope=lambda i,j:(ys[i]-ys[j])/(xs[i]-xs[j])
    residual=lambda i,j:sum(w for x,y,w in zip(xs,ys,m) if y!=ys[i]+slope(i,j)*(x-xs[i]))
    d=min(residual(i,j) for i,j in combinations(range(k),2))
    R=residual(0,1);q=max([m[i] for i in range(2,k) if slope(0,i)!=slope(0,1)]+[0])
    check('weighted affine defect inequalities',q<=d<=R<=(k-2)*q)
    check('affine iff zero defect',(d==0)==(q==0))

# Exact symmetric rank sketch, including indefinite residuals,
# nongeneric sketches, and exact polynomial Horner actions.
trials=60; failed=0
for z in range(trials):
    m=[rng.randrange(1,4) for _ in range(4)];n=sum(m)
    xs=list(map(F,[1,2,4,7]));ys=[F(3),F(5),F(10),F(10)] # residuals +1,-5 relative to 2x+1
    pc=interp(xs,ys);pc[0]-=1;pc[1]-=2
    Q=rotations(n);Qt=tr(Q)
    v=[x for x,c in zip(xs,m) for _ in range(c)]
    w=[y-2*x-1 for x,y,c in zip(xs,ys,m) for _ in range(c)]
    A=mm(mm(Q,diag(v)),Qt);S=mm(mm(Q,diag(w)),Qt);R=sum(x!=0 for x in w)
    # Guaranteed bad sketch, then guaranteed good coordinate sketch at D.
    Tbad=zeros(n,R);check('singular sketch rejected',inv(mm(tr(Tbad),poly_action(pc,A,Tbad))) is None)
    T0=zeros(n,R);cols=[i for i,x in enumerate(w) if x]
    for j,i in enumerate(cols):T0[i][j]=1
    Z0=poly_action(pc,diag(v),T0);B0=mm(tr(T0),Z0)
    check('diagonal chart coordinate sketch succeeds',inv(B0) is not None)
    for tries in range(100):
        T=[[F(rng.randrange(1,2*R+1)) for _ in range(R)] for _ in range(n)]
        Z=poly_action(pc,A,T);check('skinny Horner action',Z==mm(S,T));B=mm(tr(T),Z);Bi=inv(B)
        if Bi is None:failed+=1;continue
        check('exact indefinite symmetric sketch reconstruction',mm(mm(Z,Bi),tr(Z))==S)
        check('final function equals direct conjugation',add(add(mm(mm(Z,Bi),tr(Z)),sc(2,A)),eye(n))==mm(mm(Q,diag([y for y,c in zip(ys,m) for _ in range(c)])),Qt))
        break
    else:raise AssertionError('all randomized attempts failed')

# Exact exponent values and continuity at threshold.
E=lambda r: F(2) if r<=F(1,2) else 1+r+1/(4*r)
for r,value in [(F(0),F(2)),(F(1,3),F(2)),(F(1,2),F(2)),(F(2,3),F(49,24)),(F(3,4),F(25,12)),(F(9,10),F(98,45)),(F(1),F(9,4))]:
    check('exponent table',E(r)==value)
    if r:check('rectangular formula algebra',E(r)==2+max(F(0),2*r-1)**2/(4*r))

print(json.dumps({'status':'PASS','seed':20261203,'checks':counts,'total_assertions':sum(counts.values()),'random_sketch_failed_trials':failed,'note':'Exact finite Fraction computations; not an asymptotic algorithm, formal proof, or independent validation of the imported theorem.'},indent=2,sort_keys=True))
