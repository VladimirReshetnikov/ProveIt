#!/usr/bin/env python3
"""Exact checks of proof ingredients, not a verifier of the general theorem."""
from fractions import Fraction as F
from math import isqrt
from itertools import product
import sympy as s


def heptagon_moments():
    r = s.symbols('r', positive=True)
    y = s.symbols('y1 y3 y4', nonzero=True)
    coords = [(s.Matrix([1, 0, 0]), s.zeros(3, 1), -2)]
    for j, yy, w in zip((1, 3, 4), y, (2, -2, 1)):
        for sign in (1, -1):
            coords.append((s.Matrix([1, j, sign*yy]),
                           s.Matrix([0, 0, sign*j/yy]), w))
    sub = dict(zip([z**2 for z in y], [j*(2*r-j) for j in (1, 3, 4)]))
    moments = sum((w*p*p.T for p, dp, w in coords), s.zeros(3))
    mixed = sum((w*p*dp.T for p, dp, w in coords), s.zeros(3))
    assert moments.applyfunc(lambda z:s.expand(z).subs(sub).simplify()) == s.zeros(3)
    assert mixed.applyfunc(s.simplify) == s.zeros(3)
    energy = sum((w*(dp.T*dp)[0] for p, dp, w in coords), s.S(0))
    target = 24/((2*r-1)*(2*r-3)*(2*r-4))
    assert s.factor(energy.subs(sub)-target) == 0
    print('Heptagon: both matrix moments vanish; energy =', s.factor(target))


def generic_moments():
    # Rational samples verify the interpolation identities; the formal proof
    # prescribes a derivation only at algebraically independent parameters.
    ts = list(map(s.Rational, [-4, -3, -1, 0, 2, 5, 7]))
    cs = [(1+t*t)**2/s.prod(t-u for u in ts if t != u) for t in ts]
    lam = s.Integer(11)
    ps = [s.Matrix([1, (1-t*t)/(1+t*t), 2*t/(1+t*t)]) for t in ts]
    vs = [1/(lam+t) for t in ts]
    ws = [(lam+t)*c for t,c in zip(ts,cs)]
    dps = [s.Matrix([0,-p[2]*v,p[1]*v]) for p,v in zip(ps,vs)]
    assert sum((c*p*p.T for c,p in zip(cs,ps)), s.zeros(3)) == s.zeros(3)
    assert sum((w*p*p.T for w,p in zip(ws,ps)), s.zeros(3)) == s.zeros(3)
    assert sum((w*p*dp.T for w,p,dp in zip(ws,ps,dps)), s.zeros(3)) == s.zeros(3)
    energy = sum(w*v*v for w,v in zip(ws,vs))
    assert energy != 0
    print('Seven-node interpolation and mixed moments: exact checks pass; sample energy =', energy)
    print('  (The rational sample itself is Ramsey; velocities are symbolic test data.)')


def block_identity():
    X,Y=s.symbols('X Y')
    a,b,c,d=s.symbols('a b c d')
    M=s.Matrix([[a,b],[c,d]])
    v=lambda z:s.Matrix([z,1])
    det=s.Matrix.hstack(M.adjugate()*v(X),M.adjugate()*v(Y)).det()
    assert s.expand(det-M.det()*(X-Y)) == 0
    bvec=lambda z:s.Matrix([1+z*z,1-z*z,2*z])
    J=s.diag(-1,1,1)
    assert s.expand((bvec(X).T*J*bvec(Y))[0]+2*(X-Y)**2)==0
    print('Projective two-block determinant and circle normalization: symbolic checks pass')


def finite_certificate_example():
    # Exact rational unit-circle triangle. Check the certificate by actual
    # polynomial ideal reductions. It is illustrative, not a full solver.
    X=s.symbols('x0:6'); Y=s.symbols('y0:6')
    pts=[1,0,0,1,-1,0]
    gs=[x-v for x,v in zip(X,pts)]
    jt=gs+[y-v for y,v in zip(Y,pts)]
    gb=s.groebner(jt,*X,*Y,domain=s.QQ)
    C=s.diag(-1,1,1)
    for i in range(3):
        p=s.Matrix([1,*X[2*i:2*i+2]])
        q=s.Matrix([1,*Y[2*i:2*i+2]])
        assert gb.reduce((p.T*C*q)[0])[1]==0
    assert C[1:3,1:3]==s.eye(2)
    print('Finite certificate: Groebner ideal reductions for a rational triangle pass')


def scaled_parameter_prefix(bits,N):
    """Approximate r(b) using only the needed prefix of a binary stream.
    bits(j) is zero-index-independent: its argument starts at j=1.
    Return a dyadic with absolute error <= 2**(-N)."""
    out=F(3)
    j=1
    while j*j <= (N+2).bit_length():
        L=1<<(j*j)
        if L>N+2: break
        if bits(j): out+=F(1,1<<(L+1))
        j+=1
    return out


def sqrt_bounds(x, bits):
    """Exact rational interval for sqrt(x), width <= 2**(-bits)."""
    assert x>=0
    scale=1<<bits
    k=isqrt((x.numerator*scale*scale)//x.denominator)
    lo,hi=F(k,scale),F(k+1,scale)
    assert lo*lo<=x<hi*hi
    return lo,hi


def heptagon_name(bits,N):
    """Return rational N-bit approximations to the normalized heptagon.
    Error proof: use r approximation error <= 2**(-N-6) and the
    derivative bound 4 for normalized coordinates on [3,13/4]; use
    N+6-bit square-root rounding. Total error < 2**(-N)."""
    r=scaled_parameter_prefix(bits,N+6)
    ans=[(F(-1),F(0))]
    for j in (1,3,4):
        lo,hi=sqrt_bounds(F(j)*(2*r-j),N+6)
        y=(lo+hi)/(2*r)
        for sign in (1,-1):
            ans.append((F(j)/r-1,sign*y))
    return ans


def name_checks():
    # Exact sample prefixes. Include j=3 (L=512) to test the sparse code.
    for mask in range(16):
        bit=lambda j: (mask>>(j-1))&1 if j<=4 else 0
        # Avoid materializing the astronomically large exponents: for j=4,
        # L=65536 is still manageable in integer arithmetic.
        exact=F(3)+sum((F(1,1<<((1<<(j*j))+1)) for j in range(1,5) if bit(j)),F(0))
        assert F(3)<=exact<=F(13,4)
        for N in (1,8,32,128,520):
            approx=scaled_parameter_prefix(bit,N)
            assert 0<=exact-approx<=F(1,1<<N)
            points=heptagon_name(bit,N)
            assert len(points)==7
            tol=F(1,1<<N)
            for j,k in zip((1,3,4),(1,3,5)):
                x,y=points[k]
                assert abs(x-(F(j)/exact-1))<=tol
                low,high=sqrt_bounds(F(j)*(2*exact-j),N+8)
                low/=exact; high/=exact
                assert y-tol<=low<=high<=y+tol
                assert points[k+1]==(x,-y)
    print('Dyadic Liouville prefixes and seven normalized point names: 80 exact interval tests pass')

if __name__=='__main__':
    heptagon_moments(); generic_moments(); block_identity(); finite_certificate_example(); name_checks()
    print('All exact finite checks passed.')
