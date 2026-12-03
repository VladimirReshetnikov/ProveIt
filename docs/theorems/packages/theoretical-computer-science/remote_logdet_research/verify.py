#!/usr/bin/env python3
"""Exact small-instance checks, not a fast determinant or MM implementation."""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb
from random import Random
import sympy as sp

RNG = Random(20261202)

def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a or [F(0)]

def add(a, b):
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])

def mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return trim(out)

def scale(a, c):
    return trim([c*x for x in a])

def coeff(a, k):
    return a[k] if 0 <= k < len(a) else F(0)

def ev(a, x):
    s = F(0)
    for c in reversed(a):
        s = s*x+c
    return s

def inv_series(q, k):
    h = [1/q[0]]
    for i in range(1, k+1):
        h.append(-sum(q[j]*h[i-j] for j in range(1, min(i+1,len(q))))/q[0])
    return h

def rational_coeff(a, b, k):
    """Bostan--Mori with slow exact polynomial arithmetic."""
    while k:
        bneg = [(-1)**i*x for i, x in enumerate(b)]
        a = trim(mul(a, bneg)[k%2::2])
        bb = mul(b, bneg)
        assert all(x == 0 for x in bb[1::2])
        b = trim(bb[::2])
        k //= 2
    return a[0]/b[0]

def log_coeff(q, k):
    deriv = trim([i*q[i] for i in range(1,len(q))])
    return rational_coeff(deriv, q, k-1)/k

def direct_log(q, k):
    # Independent formal expansion log(1+u) = sum (-1)^(r+1) u^r/r.
    u = list(q); u[0] -= 1
    v = [F(1)]; ans = F(0)
    for r in range(1,k+1):
        v = mul(v,u)[:k+1]
        ans += (-1)**(r+1)*coeff(v,k)/r
    return ans

def det_poly(A):
    n = len(A); out = [F(0)]
    for p in permutations(range(n)):
        term = [F((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)))]
        for i,j in enumerate(p):
            term = mul(term,A[i][j])
        out = add(out, term)
    return out

def matmul(A,B):
    n = len(A)
    return [[sum((A[i][k]*B[k][j] for k in range(n)),F(0)) for j in range(n)] for i in range(n)]

def traceprod(A,B,C):
    T=matmul(matmul(A,B),C)
    return sum(T[i][i] for i in range(len(T)))

def randmat(n):
    return [[F(RNG.randint(-3,3)) for j in range(n)] for i in range(n)]

def trace_poly(A,B,C):
    n=len(A);out=[F(0)]
    for i,j,k in product(range(n),repeat=3):
        out=add(out,mul(mul(A[i][j],B[j][k]),C[k][i]))
    return out

def interpolate(xs, ys):
    out=[F(0)]
    for i,x in enumerate(xs):
        base=[F(1)]
        for j,y in enumerate(xs):
            if i!=j: base=scale(mul(base,[-y,F(1)]),1/(x-y))
        out=add(out,scale(base,ys[i]))
    return out

def check_rational():
    count=0
    for n,d in product(range(1,4),range(1,5)):
        for _ in range(4):
            A=[[[F(int(i==j))]+[F(RNG.randint(-2,2),2) for _ in range(d)]
                 for j in range(n)] for i in range(n)]
            for i in range(n):
                for j in range(i): A[i][j]=list(A[j][i])
            q=det_poly(A); assert q[0]==1
            for k in (1,2,3,4,7,12):
                assert log_coeff(q,k)==direct_log(q,k),(n,d,k)
                count+=1
    # Distant coefficient on a diagonal product with known reciprocal roots.
    roots=[F(1,2),F(-2,3),F(3,5),F(1)]
    q=[F(1)]
    for x in roots:q=mul(q,[F(1),-x])
    for k in (50,123,1024):
        assert log_coeff(q,k)==-sum(x**k for x in roots)/k
        count+=1
    print(f'Rational coefficient extraction vs direct formal log / root sum: {count} checks')

def check_period_and_interpolation():
    checks=0
    for e in range(1,25):
        m=(e+3)//4;r=m-1
        assert 4*r<e and 2*r+1<=e
        xs=[F(i+1) for i in range(m)]
        p=2
        Xs,Ys,Zs=([randmat(p) for _ in range(m)] for _ in range(3))
        X=[[interpolate(xs,[a[i][j] for a in Xs]) for j in range(p)] for i in range(p)]
        Y=[[interpolate(xs,[a[i][j] for a in Ys]) for j in range(p)] for i in range(p)]
        Z=[[[sum(xs[z]**(2*r-j)*Zs[z][a][b] for z in range(m))
             for j in range(2*r+1)] for b in range(p)] for a in range(p)]
        H=trace_poly(X,Y,Z)
        expected=sum(traceprod(Xs[i],Ys[i],Zs[i]) for i in range(m))
        assert coeff(H,2*r)==expected
        for K in list(range(3*e,4*e+1))+[10**6+e,10**9+3]:
            S=3+(K-2*r-3)%e
            s1=max(1,S-1-(e-r));s2=S-1-s1
            assert 1<=s1<=e-r and 1<=s2<=e-r
            q=(K-S-2*r)//e
            assert q>=0 and (K-S-2*r)%e==0
            hits=[j for j in range(4*r+1) if K-S-j>=0 and (K-S-j)%e==0]
            assert hits==[2*r]
            # At delta=1 the closed coefficient formula needs no giant series.
            actual=sum(comb((K-S-j)//e+2,2)*coeff(H,j) for j in hits)
            assert actual==comb(q+2,2)*expected
            checks+=1
    print(f'Periodic isolation and independent 2x2 product restrictions: {checks} checks')

def check_symmetric_jet():
    # Independently expand a 3x3 scalar-block determinant in symbolic variables.
    t,a,b,c=sp.symbols('t a b c');count=0
    for e,K in [(1,3),(1,7),(2,6),(3,11),(5,19),(7,29)]:
        f=1-sp.Rational(2,3)*t**e
        r=(e+3)//4-1; S=3+(K-2*r-3)%e
        s1=max(1,S-1-(e-r));s2=S-1-s1
        X=1+t**r;Y=2-t**r;Z=3+t**(2*r)
        M=sp.Matrix([[f,a*t**s1*X,c*t*Z],[a*t**s1*X,f,b*t**s2*Y],[c*t*Z,b*t**s2*Y,f]])
        D=sp.Poly(M.det(),a,b,c)
        # No linear terms in the perturbation: in log(D) the mixed cubic
        # coefficient is precisely the mixed cubic in D divided by f^3.
        for mon in [(1,0,0),(0,1,0),(0,0,1)]:assert D.coeff_monomial(mon)==0
        u=sp.expand(D.coeff_monomial((1,1,1)))
        assert sp.expand(u-2*t**S*X*Y*Z)==0
        direct=sp.series(u/f**3,t,0,K+1).removeO().expand().coeff(t,K)
        q=(K-S-2*r)//e
        expected=2*sp.binomial(q+2,2)*sp.Rational(2,3)**q*sp.expand(X*Y*Z).coeff(t,2*r)
        assert direct==expected
        count+=1
    print(f'Independent symbolic symmetric-block determinant jet checks: {count}')

def quotient_length(G, n):
    # Count standard monomials for the zero-dimensional Groebner basis.
    lm=[p.LM(order=G.order).exponents for p in G.polys]
    bounds=[]
    for i in range(n):
        pure=[a[i] for a in lm if a[i] and all(a[j]==0 for j in range(n) if j!=i)]
        assert pure, lm
        bounds.append(min(pure))
    return sum(not any(all(x>=y for x,y in zip(a,b)) for b in lm)
               for a in product(*(range(b) for b in bounds)))

def check_degree():
    count=0
    for d,maxk in [(1,8),(2,9),(3,8),(4,7)]:
        c=sp.symbols(f'c1:{d+1}')
        for K in range(d+1,maxk+1):
            h=[sp.Integer(1)]
            for k in range(1,K):
                h.append(sp.expand(-sum(c[j-1]*h[k-j] for j in range(1,min(d,k)+1))))
            gradient=[h[K-j] for j in range(1,d+1)]
            # A concrete integer output fiber. The projective argument in the
            # proof guarantees the scheme length, even if this fiber ramifies.
            y=[sp.Integer(2*j+3) for j in range(d)]
            G=sp.groebner([a-b for a,b in zip(gradient,y)],*c,order='grevlex',domain=sp.QQ)
            assert G.is_zero_dimensional
            length=quotient_length(G,d)
            assert length==comb(K-1,d),(d,K,length)
            count+=1
    print(f'Exact gradient-fiber lengths via Groebner standard monomials: {count} checks')

if __name__=='__main__':
    check_rational();check_period_and_interpolation();check_symmetric_jet();check_degree()
    print('All finite checks passed. These do not validate the imported complexity theorems.')
