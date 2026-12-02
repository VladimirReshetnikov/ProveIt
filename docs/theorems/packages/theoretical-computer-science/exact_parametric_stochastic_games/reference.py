"""Exact reference for symbolic continuation (not a fast numerical game solver).

Requires SymPy. The oracle enumerates policy pairs for small cyclic games and
uses ordinary DAG evaluation for acyclic games. All arithmetic is exact.
The polynomial root gap uses the discriminant proof's tighter arithmetic
bound rather than the deliberately generous K in the paper.
"""
from itertools import product
from dataclasses import dataclass
from math import factorial
import random
import sympy as S

X = S.Symbol('x')
R = S.Rational

@dataclass
class Game:
    owners: tuple  # +1 max, -1 min
    actions: tuple  # per state: (offset, tuple of continuation entries)
    @property
    def n(self): return len(self.owners)


def row(b, qs):
    return S.sympify(b), tuple(map(S.sympify, qs))


def evaluate(g, s):
    return [[(S.cancel(b.subs(X,s)), [S.cancel(q.subs(X,s)) for q in qs])
             for b,qs in ac] for ac in g.actions]


def best(g, ev, val):
    choices=[]
    for sign, ac in zip(g.owners, ev):
        scores=[b+sum(q*v for q,v in zip(qs,val)) for b,qs in ac]
        choices.append((max if sign==1 else min)(range(len(ac)), key=lambda a:scores[a]))
    return tuple(choices)


def numeric(g, s):
    ev=evaluate(g,s)
    if all(all(q==0 for q in qs[i:]) for i,ac in enumerate(ev) for b,qs in ac):
        v=[]
        for i, ac in enumerate(ev):
            scores=[b+sum(q*u for q,u in zip(qs,v)) for b,qs in ac]
            v.append((max if g.owners[i]==1 else min)(scores))
        return tuple(v),best(g,ev,v)
    for p in product(*(range(len(ac)) for ac in ev)):
        A=S.eye(g.n); c=S.zeros(g.n,1)
        for i,a in enumerate(p):
            b,qs=ev[i][a]; c[i]=b
            for j,q in enumerate(qs): A[i,j]-=q
        v=tuple(A.inv()*c)
        greedy=best(g,ev,v)
        if all(ev[i][greedy[i]][0]+sum(q*u for q,u in zip(ev[i][greedy[i]][1],v))==v[i] for i in range(g.n)):
            return v,greedy
    raise AssertionError('no saddle')


def pz(expr):
    return S.Poly(S.cancel(expr),X,domain=S.ZZ)

def norm(p): return sum(abs(int(c)) for c in p.all_coeffs())

def deg(p): return max(0,int(p.degree())) if not p.is_zero else 0

def evp(p,t):
    y=S.Integer(0)
    for c in p.all_coeffs(): y=y*t+c
    return y


def prepare(g):
    # Product of integer denominators, including constant denominators.
    Q=S.Poly(1,X,domain=S.ZZ)
    for ac in g.actions:
        for b,qs in ac:
            for f in (b,)+qs:
                num,den=S.fraction(S.cancel(f))
                dn,_=S.Poly(num,X,domain=S.QQ).clear_denoms(convert=True)
                _,dp=S.Poly(den,X,domain=S.QQ).clear_denoms(convert=True)
                Q*=dp*dn
    Q2=Q*Q
    rows=[]
    for i,ac in enumerate(g.actions):
        rows.append([(tuple(pz(Q2.as_expr()*((1 if i==j else 0)-q)) for j,q in enumerate(qs)),pz(Q2.as_expr()*b)) for b,qs in ac])
    polys=[f for ac in rows for A,c in ac for f in (*A,c)]
    d=max(1,*(deg(f) for f in polys)); H=max(2,*(norm(f) for f in polys))
    J=factorial(g.n)*H**g.n; m=(g.n+1)*d; A=(g.n+1)*H*J
    # Constant continuation matrices with affine RHS give affine residuals.
    if all(deg(c)<=1 and all(deg(f)==0 for f in a) for ac in rows for a,c in ac): m=1
    ell=A.bit_length(); k=2*m
    # From |disc|>=1: -log2(gap) <= 2 ell(k-1) + (2ell+2)(k(k-1)/2-1).
    K=2+2*ell*(k-1)+(2*ell+2)*(k*(k-1)//2-1)
    return rows,R(1,2**K),K


def certificate(g, rows, p):
    n=g.n; A=S.Matrix([[f.as_expr() for f in rows[i][a][0]] for i,a in enumerate(p)])
    b=S.Matrix([rows[i][a][1].as_expr() for i,a in enumerate(p)])
    D=pz(A.det(method='domain-ge'))
    if all(A[i,j]==0 for i in range(n) for j in range(i+1,n)):
        v=[]
        for i in range(n): v.append(S.cancel((b[i]-sum(A[i,j]*v[j] for j in range(i)))/A[i,i]))
    else:
        v=list(map(S.cancel,A.inv()*b))
    N=[pz(D.as_expr()*u) for u in v]
    F=[]
    for i, ac in enumerate(rows):
        for a,(M,c) in enumerate(ac):
            f=g.owners[i]*(sum((M[j]*N[j] for j in range(n)), S.Poly(0,X,domain=S.ZZ))-c*D)
            if a==p[i]: assert f.is_zero
            if not f.is_zero: F.append(f)
    return D,tuple(N),tuple(F)


def roots(F, delta):
    intervals=[]
    for f in F:
        if deg(f)==0: continue
        # eps is exact; endpoints are allowed to be rational singleton roots.
        for (l,u),_mult in f.intervals(eps=delta/32,inf=0,sup=1):
            if u<=0 or l>=1: continue
            assert u-l<delta/16
            intervals.append((l,u))
    intervals.sort()
    merged=[]
    for l,u in intervals:
        if merged and l<=merged[-1][1]:
            # Same root: intersect the closed isolating intervals.
            ll,uu=merged[-1]; merged[-1]=(max(ll,l),min(uu,u))
        else: merged.append((l,u))
    return merged


def walk(g):
    rows,delta,K=prepare(g)
    left=(S.Integer(0),S.Integer(0)); pieces=[]; calls=0
    while left[1]<1:
        s=left[1]+delta/8
        assert 0<s<1
        value,p=numeric(g,s); calls+=1
        D,N,F=certificate(g,rows,p)
        assert evp(D,s)>0 and all(evp(f,s)>=0 for f in F)
        assert tuple(evp(n,s)/evp(D,s) for n in N)==value
        right=(S.Integer(1),S.Integer(1))
        for l,u in roots(F,delta):
            if u<s: continue
            assert l>s
            z=u+delta/8
            assert z<1
            if any(evp(f,z)<0 for f in F):
                right=(l,u); break
        pieces.append((left,right,D,N,p,F))
        assert left[1]<right[0]
        left=right
    assert calls==len(pieces)
    return pieces,K


def check(g,pieces):
    rows,delta,_=prepare(g)
    assert pieces[0][0]==(0,0) and pieces[-1][1]==(1,1)
    for i,(l,r,D,N,p,F) in enumerate(pieces):
        if i:
            assert pieces[i-1][1]==l
            _,_,D0,N0,*_=pieces[i-1]
            assert any(a*D0!=b*D for a,b in zip(N,N0))
        # Independent interval certificate: recompute residuals and inspect
        # every root gap contained in the reported piece. Continuity handles ties.
        assert certificate(g,rows,p)==(D,N,F)
        witnesses=[l[1]+delta/8]
        for a,b in roots(F,delta):
            if b<=l[1] or a>=r[0] or (a<=l[1] and b>=l[0]) or (a<=r[1] and b>=r[0]):
                continue
            assert a>l[1] and b<r[0]
            witnesses.append(b+delta/8)
        assert all(l[1]<s<r[0] and evp(D,s)>0 and all(evp(f,s)>=0 for f in F) for s in witnesses)
        for t in (R(1,4),R(1,2),R(3,4)):
            s=(1-t)*l[1]+t*r[0]
            v,_=numeric(g,s)
            assert tuple(evp(n,s)/evp(D,s) for n in N)==v
            assert all(evp(f,s)>=0 for f in F)
    return len(pieces)


def tent(k):
    n=3*(k+1); owners=[]; acts=[]
    def z():return [0]*n
    for b in (X,1-X,-1): owners.append(1); acts.append((row(b,z()),))
    for j in range(k):
        u,v,c=3*j,3*j+1,3*j+2
        us=[];vs=[]
        for idx in (u,v):
            q=z();q[idx]=R(1,2);us.append(row(0,q))
            q=z();q[idx]=R(1,2);q[c]=R(1,4);vs.append(row(0,q))
        q=z();q[c]=R(1,4)
        owners.extend((-1,1,1));acts.extend((tuple(us),tuple(vs),(row(0,q),)))
    return Game(tuple(owners),tuple(acts))


def run():
    tests=0; total=0
    cases=[('irrational switch',Game((1,),((row(X**2,[0]),row(R(1,2),[0])),)),2),
           ('isolated tie',Game((1,),((row(0,[0]),row(-(X-R(1,3))**2,[0])),)),1),
           ('rational denominators',Game((-1,),((row(1/(1+X),[X/3]),row(1,[0])),)),1),
           ('endpoint pole',Game((1,),((row(-1/X,[0]),row(-2,[0])),)),2),
           ('three actions',Game((1,),((row(X,[0]),row(1-X,[0]),row(R(2,3),[0])),)),3)]
    for name,g,expected in cases:
        pieces,K=walk(g); n=check(g,pieces); assert n==expected,(name,n,expected)
        print(f'{name}: {n} pieces, separation exponent {K}',flush=True); tests+=1; total+=n
    rng=random.Random(20261201)
    for _ in range(6):
        n=2; ac=[]
        for i in range(n):
            a=[]
            for j in range(2):
                qs=[R(rng.randint(0,2),8) for _ in range(n)]
                b=R(rng.randint(-3,3),3)+R(rng.randint(-4,4),4)*X
                a.append(row(b,qs))
            ac.append(tuple(a))
        g=Game((1,-1),tuple(ac)); ps,K=walk(g); total+=check(g,ps);tests+=1
    print('6 random cyclic two-player cases passed',flush=True)
    for k in range(1,5):
        g=tent(k); ps,K=walk(g); n=check(g,ps); assert n==2**k
        assert [a[1][0] for a in ps]==[R(j,2**k) for j in range(1,2**k+1)]
        print(f'tent k={k}: {n} pieces, {g.n} live states',flush=True); tests+=1; total+=n
    print(f'PASS: {tests} games, {total} emitted pieces; all exact consistency checks passed.',flush=True)

if __name__=='__main__': run()
