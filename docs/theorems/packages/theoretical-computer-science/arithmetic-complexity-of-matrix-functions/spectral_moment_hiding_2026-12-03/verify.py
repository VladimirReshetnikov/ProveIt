#!/usr/bin/env python3
"""Exact, standard-library finite identity tests (not an asymptotic proof)."""
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random
import json

rng = Random(20261203)
checks = {}
def check(label, predicate):
    assert predicate, label
    checks[label] = checks.get(label, 0) + 1

def zero(n,m=None): return [[F(0) for _ in range(n if m is None else m)] for _ in range(n)]
def eye(n):
    a=zero(n)
    for i in range(n): a[i][i]=F(1)
    return a

def tr(a): return sum(a[i][i] for i in range(len(a)))
def trans(a): return [list(row) for row in zip(*a)]
def add(a,b): return [[x+y for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def scale(a,c): return [[x*c for x in row] for row in a]
def mul(a,b):
    c=zero(len(a),len(b[0]))
    for i,ar in enumerate(a):
        for k,x in enumerate(ar):
            if x:
                for j,y in enumerate(b[k]):
                    if y: c[i][j]+=x*y
    return c

def mpow(a,j):
    out=eye(len(a))
    for _ in range(j): out=mul(out,a)
    return out

def inv(a):
    n=len(a); b=[r+s for r,s in zip([r[:] for r in a],eye(n))]
    for i in range(n):
        p=next(j for j in range(i,n) if b[j][i]); b[i],b[p]=b[p],b[i]
        x=b[i][i]; b[i]=[y/x for y in b[i]]
        for j in range(n):
            if j!=i:
                x=b[j][i]
                if x: b[j]=[u-x*v for u,v in zip(b[j],b[i])]
    return [r[n:] for r in b]

def det(a):
    b=[r[:] for r in a]; out=F(1); n=len(b)
    for i in range(n):
        p=next((j for j in range(i,n) if b[j][i]),None)
        if p is None: return F(0)
        if p!=i: b[i],b[p]=b[p],b[i]; out=-out
        x=b[i][i]; out*=x
        for j in range(i+1,n):
            q=b[j][i]/x
            if q:
                for k in range(i+1,n): b[j][k]-=q*b[i][k]
            b[j][i]=F(0)
    return out

def block(a,b,i,j):
    d=len(b)
    for u in range(d): a[i*d+u][j*d:(j+1)*d]=b[u][:]

def random_so(d):
    # Rational Givens rotations, each determinant +1. Small rational parameters.
    u=eye(d)
    for _ in range(d):
        i,j=rng.sample(range(d),2); t=F(rng.randint(-2,2),17)
        c=(1-t*t)/(1+t*t); s=2*t/(1+t*t)
        for row in u:
            x,y=row[i],row[j]; row[i],row[j]=c*x-s*y,s*x+c*y
    check('orthogonal rotations',mul(u,trans(u))==eye(d) and det(u)==1)
    return u

def cycle(us,pad=0):
    L,d=len(us),len(us[0]); n=L*d+pad; w=zero(n); s=zero(n); t=zero(n)
    for i,u in enumerate(us):
        j=(i+1)%L
        block(w,u,i,j)
        v=s if i%2==0 else t
        block(v,u,i,j); block(v,trans(u),j,i)
    return w,s,t

def holonomy(us):
    h=eye(len(us[0]))
    for u in us:h=mul(h,u)
    return h

def a0(j,eta):
    return sum(F(comb(j,2*h)*comb(2*h,h))*eta**(2*h) for h in range(j//2+1))

def D(j,x):
    val=F(0)
    for bits in product((0,1),repeat=2*j):
        stack=[]
        for i,b in enumerate(bits):
            if b:
                a=i%2
                if stack and stack[-1]==a:stack.pop()
                else:stack.append(a)
        if not stack:val+=x**sum(bits)
    return val

def newton(ps):
    es=[F(1)]
    for j in range(1,len(ps)+1):
        es.append(sum((-1)**(i-1)*es[j-i]*ps[i-1] for i in range(1,j+1))/j)
    return es

def charcoeff_direct(a,k):
    # Independent principal-minor definition, only used at small dimension/order.
    from itertools import combinations
    n=len(a)
    return sum(det([[a[i][j] for j in inds] for i in inds]) for inds in combinations(range(n),k))

def test_single():
    for L in range(3,8):
        for trial in range(2):
            d=3; pad=trial; n=L*d+pad; eta=F(1,7+trial)
            us=[random_so(d) for _ in range(L)]; h=holonomy(us)
            w,_,_=cycle(us,pad); a=add(eye(n),scale(add(w,trans(w)),eta))
            check('unit diagonal',all(a[i][i]==1 for i in range(n)))
            check('symmetric matrix',a==trans(a))
            ps=[]; p=eye(n)
            for j in range(1,L+1):
                p=mul(p,a); actual=tr(p); ps.append(actual)
                pred=L*d*a0(j,eta)+pad
                if j==L:pred+=2*L*eta**L*tr(h)
                check('single winding moments',actual==pred)
            # A second tuple with all edges I has exactly the same prefix.
            base_ps=[L*d*a0(j,eta)+pad+(2*L*eta**L*d if j==L else 0) for j in range(1,L+1)]
            es,es0=newton(ps),newton(base_ps)
            check('Newton constant prefix',es[:-1]==es0[:-1])
            check('Newton first varying coefficient',es[-1]-es0[-1]==F((-1)**(L-1),L)*(ps[-1]-base_ps[-1]))
            if L==3:check('direct principal minors',es[-1]==charcoeff_direct(a,L))

def test_pairs():
    for k in range(2,5):
        L=2*k; d=3; n=L*d; us=[random_so(d) for _ in range(L)]; h=holonomy(us)
        _,s,t=cycle(us); I=eye(n)
        check('involution constraints',mul(s,s)==I and mul(t,t)==I and tr(s)==tr(t)==0)
        for delta in [F(1,5),F(1,13),F(1)]:
            a,b=add(I,scale(s,delta)),add(I,scale(t,delta)); ab=mul(a,b)
            check('fixed two-point spectra',(mul(add(a,scale(I,-1)),add(a,scale(I,-1)))==scale(I,delta**2) and mul(add(b,scale(I,-1)),add(b,scale(I,-1)))==scale(I,delta**2)))
            if delta<1:
                check('fixed product determinant',det(a)==det(b)==(1-delta**2)**(n//2) and det(ab)==(1-delta**2)**n)
            else:
                p,q=scale(a,F(1,2)),scale(b,F(1,2))
                check('projection constraints',mul(p,p)==p and mul(q,q)==q and tr(p)==tr(q)==n//2)
            pw=I
            for j in range(1,k+1):
                pw=mul(pw,ab); pred=n*D(j,delta)
                if j==k:pred+=2*k*delta**(2*k)*tr(h)
                check('alternating winding moments',tr(pw)==pred)
                if delta==1:check('projection moments',tr(mpow(mul(p,q),j))==pred/F(4**j))

def skew_embed(x,i,j):
    m=len(x); a=zero(3*m); block(a,x,i,j); block(a,scale(trans(x),-1),j,i); return a

def test_jet():
    for m in (1,2,3):
        d=3*m
        for _ in range(4):
            X,Y,Z=[[[F(rng.randrange(-3,4)) for _ in range(m)] for _ in range(m)] for _ in range(3)]
            K=[skew_embed(X,0,1),skew_embed(Y,1,2),skew_embed(Z,2,0)]
            us=[random_so(d) for _ in range(4)]; H=holonomy(us)
            G=[eye(d)]
            for u in us:G.append(mul(G[-1],u))
            # The coefficient of tuv along separated edge paths uses exactly
            # their first derivatives and the unchanged last edge.
            deriv=[mul(mul(trans(G[i]),K[i]),G[i+1]) for i in range(3)]
            lhs=tr(holonomy(deriv+[us[3]]))
            Haa=[r[:m] for r in H[:m]]
            rhs=tr(mul(mul(mul(X,Y),Z),Haa))
            check('generic separated third jet',lhs==rhs)
            check('invertible base compression (sample)',det(Haa)!=0)
            only=zero(d); block(only,mul(mul(X,Y),Z),0,0)
            check('skew triangle product',mul(mul(K[0],K[1]),K[2])==only)

if __name__=='__main__':
    test_single(); test_pairs(); test_jet()
    print(json.dumps({'seed':20261203,'total_passed':sum(checks.values()),'checks':checks,'scope':'Exact finite rational identity tests; not asymptotic verification or formal proof.'},indent=2,sort_keys=True))
