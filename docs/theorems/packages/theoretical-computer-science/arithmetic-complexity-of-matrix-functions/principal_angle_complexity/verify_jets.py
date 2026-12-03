#!/usr/bin/env python3
"""Exact checks of the finite identities in paper.tex. Requires SymPy.

Masks 1,2,4 correspond to t,s,u; overlapping masks multiply to zero.
All matrix and scalar entries are integers or rational numbers. No floating point.
The actual analytic paths are justified in the paper; this verifies their jets.
"""
import random
import sympy as sp
from fractions import Fraction as F

T, S, U = 1, 2, 4
FULL = 7
rng = random.Random(20261203)
checks = 0

def check(ok, message):
    global checks
    assert ok, message
    checks += 1


def rnd(a,b):
    return sp.Matrix(a,b,lambda i,j:sp.Rational(rng.randint(-3,3),rng.randint(1,3)))


def zero(x):
    return x.is_zero_matrix if isinstance(x,sp.MatrixBase) else x == 0


def clean(a):
    return {i:x for i,x in a.items() if not zero(x)}


def add(a,b):
    c=dict(a)
    for i,x in b.items(): c[i]=c[i]+x if i in c else x
    return clean(c)


def scale(a,c):
    return clean({i:c*x for i,x in a.items()})


def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j: continue
            k=i|j; z=x*y
            c[k]=c[k]+z if k in c else z
    return clean(c)


def transpose(a): return {i:x.T for i,x in a.items()}

def trace(a): return clean({i:sp.trace(x) for i,x in a.items()})

def trpow(a,d):
    p=a
    for _ in range(d-1): p=mul(p,a)
    return trace(p)


def scalar_inv(a):
    c=a[0]; assert c!=0
    d=scale({i:x for i,x in a.items() if i},-1/c)
    out={0:sp.Integer(1)}; term=out
    for _ in range(3):
        term=mul(term,d); out=add(out,term)
    return scale(out,1/c)


def get(a,i): return a.get(i,0)

def block(M,rows,cols,X): M[rows:rows+X.rows,cols:cols+X.cols]=X

def rational_moments_test(moments, coefficient, description):
    """R=(z2+z1^2)/(1+z3^2), applied to three moment jets."""
    z1,z2,z3=sp.symbols('z1 z2 z3'); z=(z1,z2,z3)
    R=(z2+z1**2)/(1+z3**2)
    m1,m2,m3=moments[:3]
    result=mul(add(m2,mul(m1,m1)), scalar_inv(add({0:sp.Integer(1)},mul(m3,m3))))
    vals={v:get(m,0) for v,m in zip(z,(m1,m2,m3))}
    expected=sum(sp.diff(R,v).subs(vals)*coefficient(j) for j,v in enumerate(z,1))
    check(get(result,FULL)==expected, description+' rational coefficient')
    check(all(i in (0,FULL) for i in result), description+' no proper rational coefficients')


def frame_case(r,l,k,pad=0):
    # Optional common padding and three extra independent scalar angle pairs.
    N=2*r+k+l+pad+6; p=r+pad+3; q=r+k+pad+3
    c=sp.Rational(3,5); e=sp.Rational(4,5); lam=c*c
    L=2*r+k; W=L+l; bg=W+pad
    U0=sp.zeros(N,p); V0=sp.zeros(N,q)
    block(U0,0,0,sp.eye(r)); block(V0,0,0,c*sp.eye(r)); block(V0,r,0,e*sp.eye(r))
    block(V0,2*r,r,sp.eye(k))
    if pad:
        block(U0,W,r,sp.eye(pad)); block(V0,W,r+k,sp.eye(pad))
    for i,(a,b) in enumerate([(sp.Rational(3,5),sp.Rational(4,5)),(sp.Rational(5,13),sp.Rational(12,13)),(sp.Rational(8,17),sp.Rational(15,17))]):
        U0[bg+2*i,r+pad+i]=1; V0[bg+2*i,r+k+pad+i]=a; V0[bg+2*i+1,r+k+pad+i]=b
    A=rnd(l,r); B=rnd(l,k); C=rnd(r,k)
    Ah=sp.zeros(N,p); Bh=sp.zeros(N,q); Ch=sp.zeros(N,p)
    block(Ah,L,0,A); block(Bh,L,r,B); block(Ch,2*r,0,C.T)
    uj={0:U0,T:Ah,U:Ch}; vj={0:V0,S:Bh}
    check(mul(transpose(uj),uj)=={0:sp.eye(p)},'U is orthonormal in J')
    check(mul(transpose(vj),vj)=={0:sp.eye(q)},'V is orthonormal in J')
    cross=mul(transpose(uj),vj); gram=mul(cross,transpose(cross))
    expected=sp.zeros(p,p); block(expected,0,0,A.T*B*C.T+C*B.T*A)
    check(get(gram,FULL)==expected,'frame full Gram coefficient')
    check(all(i in (0,FULL) for i in gram),'frame Gram proper coefficients vanish')
    tensor=sp.trace(A.T*B*C.T)
    check(tensor!=0,'nonzero trial frame tensor')
    moments=[trpow(gram,j) for j in range(1,6)]
    coeff=lambda j:2*j*lam**(j-1)*tensor
    for j,m in enumerate(moments,1):
        check(get(m,FULL)==coeff(j),f'frame moment {j}')
        check(all(i in (0,FULL) for i in m),'frame proper moment coefficients')
    rational_moments_test(moments,coeff,'frame')
    print(f'Frame: active ({r},{l},{k}), ambient {N}, tensor={tensor}, all moment/rational tests pass')


def triangle(h):
    # Select a nonzero test instance; zero trace would not test the prefactor.
    while True:
        X,Y,Z=rnd(h,h),rnd(h,h),rnd(h,h)
        if sp.trace(X*Y*Z)!=0: break
    A=sp.zeros(3*h); B=sp.zeros(3*h); C=sp.zeros(3*h)
    block(A,0,h,X);block(A,h,0,X.T)
    block(B,h,2*h,Y);block(B,2*h,h,Y.T)
    block(C,2*h,0,Z);block(C,0,2*h,Z.T)
    return A,B,C,sp.trace(X*Y*Z)


def projector_case(h,a,b,c,e):
    m=3*h; N=4*m; I=sp.eye(m); O=sp.zeros(m)
    lam=c*c
    A,B,C,tensor=triangle(h)
    check(tensor!=0,'nonzero triangle test tensor')
    check(sp.trace(A*B*C)==tensor,'symmetric triangle trace restriction')
    check(all(sp.trace(K)==0 for K in [A,B,C,A*B,A*C,B*C]),'triangle proper traces')
    U0=sp.Matrix.vstack(a*I,b*I,O,O); U1=sp.Matrix.vstack(b*A,-a*A,O,O)
    Pj=mul({0:U0,T:U1},transpose({0:U0,T:U1}))
    V0=sp.zeros(N,2*m); VB=sp.zeros(N,2*m); VC=sp.zeros(N,2*m)
    block(V0,0,0,c*I);block(V0,2*m,0,e*I);block(V0,m,m,c*I);block(V0,3*m,m,e*I)
    block(VB,0,0,B/(2*c));block(VB,2*m,0,-B/(2*e))
    block(VC,m,m,C/(2*c));block(VC,3*m,m,-C/(2*e))
    Vj={0:V0,S:VB,U:VC}
    check(mul(transpose(Vj),Vj)=={0:sp.eye(2*m)},'Q frame orthonormal in J')
    Qj=mul(Vj,transpose(Vj))
    check(set(Pj)=={0,T} and set(Qj)=={0,S,U},'no mixed projector input jets')
    check(mul(Pj,Pj)==Pj and mul(Qj,Qj)==Qj,'idempotence in J')
    check(transpose(Pj)==Pj and transpose(Qj)==Qj,'symmetry in J')
    # Compare independent dense-projector power computation with compression.
    PQ=mul(Pj,Qj)
    comp=mul(mul(transpose({0:U0,T:U1}),Qj),{0:U0,T:U1})
    expected=clean({0:lam*I,S:a*a*B,U:b*b*C,T|S:a*b*(A*B+B*A),T|U:-a*b*(A*C+C*A)})
    check(comp==expected,'projector compression formula D')
    moments=[trpow(PQ,j) for j in range(1,6)]
    coeff=lambda j: 0 if j==1 else 2*a*b*(b*b-a*a)*j*(j-1)*lam**(j-2)*tensor
    for j,M in enumerate(moments,1):
        check(M==trpow(comp,j),f'compression moment identity {j}')
        check(get(M,FULL)==coeff(j),f'projector moment {j}')
        check(all(i in (0,FULL) for i in M),'projector proper moment coefficients vanish')
    rational_moments_test(moments,coeff,'projector')
    print(f'Projectors: ambient {N}, active square {h}, tensor={tensor}, all moment/rational tests pass')


def first_moment_case(h):
    A,B=rnd(h,h),rnd(h,h)
    V=sp.Matrix.vstack(sp.eye(h),sp.zeros(h)); DA=sp.Matrix.vstack(sp.zeros(h),A); DB=sp.Matrix.vstack(sp.zeros(h),B)
    P=mul({0:V,T:DA},transpose({0:V,T:DA})); Q=mul({0:V,S:DB},transpose({0:V,S:DB}))
    j=trace(mul(P,Q)); t=sp.trace(A.T*B)
    check(get(j,T|S)==2*t,'affine trace coefficient')
    check(all(i in (0,T|S) for i in j),'affine singleton coefficients vanish')
    rat=scalar_inv(add({0:sp.Integer(1)},j))
    check(get(rat,T|S)==-2*t/(1+h)**2,'first-moment rational coefficient')
    print(f'First moment: h={h}, exact mixed coefficients pass')


def omega(a,b,c):
    x,y,z=sorted(map(F,(a,b,c)),reverse=True)
    return x+y+(max(F(0),(x+y)*z-x*y)**2/(4*x*y*z) if z else 0)


def main():
    for r,l,k,pad in [(1,3,2,0),(2,5,3,1),(3,4,2,2),(2,7,4,0)]: frame_case(r,l,k,pad)
    a,b,c,e=map(sp.Rational,['3/5','4/5','5/13','12/13'])
    projector_case(1,a,b,c,e); projector_case(2,b,a,c,e)
    first_moment_case(2); first_moment_case(4)
    for d in range(1,6):
        x=[sp.Rational(i,d+1) for i in range(1,d+1)]
        J=sp.Matrix(d,d,lambda j,i:(j+1)*x[i]**j)
        rhs=sp.factorial(d)*sp.prod(x[j]-x[i] for i in range(d) for j in range(i+1,d))
        check(J.det()==rhs and rhs!=0,'Vandermonde Jacobian')
    for a,b,expected in [(0,1,2),(F(1,2),1,2),(F(3,4),1,F(25,12)),(F(1,2),F(1,2),F(25,16)),(F(3,4),F(3,4),F(121,64)),(1,1,F(9,4))]:
        check(omega(1,a,b)==expected,'exponent table')
    for N in range(16,100):
        for p in range(1,N//2+1):
            for q in range(max(2,p),N//2+1):
                r=max(1,p//4); k=max(1,q//4); w=max(p-r,q-r-k); l=N-2*r-k-w
                check(r+k<=q and w<=q-r and 8*l>=N and 8*r>=p and 8*k>=q,'frame dimension inequalities')
    print(f'All {checks} exact assertions passed (including exhaustive small dimension inequalities).')
    print('These are finite algebraic checks, not a proof of analytic transport or the imported exponent.')

if __name__=='__main__': main()
