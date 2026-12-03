#!/usr/bin/env python3
"""Exact finite checks for the displacement-rank transfer. Requires SymPy.
Not an implementation of fast multiplication or a test of the catalogued exponent.
"""
from itertools import permutations
from random import Random
import json
import sympy as S

rng = Random(20261202)
checks = {}

def check(name, cond):
    if not bool(cond):
        raise AssertionError(name)
    checks[name] = checks.get(name, 0) + 1

def randmat(m,n):
    return S.Matrix(m,n, lambda i,j: rng.randint(-3,3))

def diag(xs):
    return S.diag(*xs)

def structured(x,y,G,H):
    return S.Matrix(len(x),len(y),lambda i,j: (G.row(i)*H.row(j).T)[0]/(x[i]-y[j]))

def onehot(n,r):
    return S.Matrix(n,r,lambda i,j: int(i%r == j))

def trace(M):
    return S.trace(M)

def det_jet(A,U,V,W):
    P,Q,R = (A.inv()*E for E in (U,V,W))
    return S.factor(A.det()*(trace(P)*trace(Q)*trace(R)-trace(P)*trace(Q*R)
        -trace(Q)*trace(P*R)-trace(R)*trace(P*Q)+trace(P*Q*R)+trace(P*R*Q)))

def inv_jet(A,U,V,W):
    I=A.inv(); P=(I*U,I*V,I*W)
    return S.factor(-sum(trace(P[i]*P[j]*P[k]*I) for i,j,k in permutations(range(3))))

def cycle(r,X,Y,Z):
    q=X.rows
    U,V,W=(S.zeros(r) for _ in range(3))
    U[:q,q:2*q]=X; V[q:2*q,2*q:3*q]=Y; W[2*q:3*q,:q]=Z
    return U,V,W

# Independent symbolic expansion at a general small base.
u,v,w,t=S.symbols('u v w t')
for n in (2,3):
    for _ in range(3):
        A=randmat(n,n)
        while not A.det(): A=randmat(n,n)
        U,V,W=(randmat(n,n) for _ in range(3))
        M=A+u*U+v*V+w*W
        d=S.expand(M.det()).coeff(u,1).coeff(v,1).coeff(w,1)
        check('determinant jet vs symbolic expansion',S.simplify(d-det_jet(A,U,V,W))==0)
        # trace inverse is sum of diagonal cofactors divided by determinant.
        f=sum(M.minor_submatrix(i,i).det() for i in range(n))/M.det()
        d=S.diff(f,u,v,w).subs({u:0,v:0,w:0})
        check('inverse trace jet vs symbolic differentiation',S.simplify(d-inv_jet(A,U,V,W))==0)

# Independent exact tests of cyclic block trace and both scalar jets.
for r in (3,4,6,7,9):
    q=r//3
    for _ in range(4):
        X,Y,Z=(randmat(q,q) for _ in range(3))
        U,V,W=cycle(r,X,Y,Z)
        expected=trace(X*Y*Z)
        check('cyclic determinant jet',det_jet(S.eye(r),U,V,W)==expected)
        check('cyclic inverse trace jet',inv_jet(S.eye(r),U,V,W)==-3*expected)
        # Numeric parameter substitution, independent of jet formulas.
        a,b,c=(rng.randint(-2,2) for _ in range(3))
        M=S.eye(r)+a*U+b*V+c*W
        check('cyclic determinant identity',M.det()==(S.eye(q)+a*b*c*Z*X*Y).det())

# Collision family with complete blocks and incomplete final block.
# Exact limits are checked entrywise; the jets at the limiting blocks are
# separately checked with the general determinant/inverse-jet formulas above.
for n,r in ((3,3),(7,3),(8,4),(13,6),(5,2),(9,1)):
    H=onehot(n,r)
    xs=[10*(i//r)+t*(i%r+1) for i in range(n)]
    ys=[10*(j//r)+t*(r+j%r+1) for j in range(n)]
    blocks=[randmat(min(r,n-h*r),min(r,n-h*r)) for h in range((n+r-1)//r)]
    G=S.zeros(n,r)
    for i in range(n):
        h,l=divmod(i,r)
        for j in range(blocks[h].cols):
            G[i,j]=(l+1-(r+j+1))*blocks[h][l,j]
    scaled=structured(xs,ys,G,H)*t
    limit=scaled.applyfunc(lambda z:S.cancel(z).limit(t,0))
    check('collision block limit',limit==S.diag(*blocks))
    B=randmat(n,r)
    target=S.diag(*blocks)*B
    # Bilinear contraction commutes with the entrywise limit.
    check('collision batched product limit',limit*B==target)
    if r>=3:
        q=r//3; full=n//r; rem=n%r
        Ds=[]; Vs=[]; Ws=[]; total=0
        for _ in range(full):
            X,Y,Z=(randmat(q,q) for _ in range(3))
            Du,Dv,Dw=cycle(r,X,Y,Z)
            Ds.append(Du); Vs.append(Dv); Ws.append(Dw); total+=trace(X*Y*Z)
        if rem: Ds.append(S.zeros(rem)); Vs.append(S.zeros(rem)); Ws.append(S.zeros(rem))
        DU,DV,DW=(S.diag(*L) for L in (Ds,Vs,Ws))
        check('direct sum determinant jet',det_jet(S.eye(n),DU,DV,DW)==total)
        check('direct sum inverse trace jet',inv_jet(S.eye(n),DU,DV,DW)==-3*total)

# Exact rational reference for recursion. Dense operations deliberately replace
# the imported fast structured multiplication primitive. A does not appear as
# a dense input to the routine, but the reference reconstructs small products.
def recursive(x,y,G,H):
    n=len(x); r=G.cols
    if n<=r:
        A=structured(x,y,G,H); I=A.inv()
        return A.det(), I*G, H.T*I
    a=n//2
    x1,x2=x[:a],x[a:]; y1,y2=y[:a],y[a:]
    G1,G2=G[:a,:],G[a:,:]; H1,H2=H[:a,:],H[a:,:]
    d1,U1,V1=recursive(x1,y1,G1,H1)
    A12=structured(x1,y2,G1,H2); A21=structured(x2,y1,G2,H1)
    I1=structured(y1,x1,-U1,V1.T)
    GS=G2-A21*U1; HS=(H2.T-V1*A12).T
    A11=structured(x1,y1,G1,H1); A22=structured(x2,y2,G2,H2)
    check('inverse displacement',I1==A11.inv())
    check('Schur displacement',structured(x2,y2,GS,HS)==A22-A21*I1*A12)
    d2,U2,V2=recursive(x2,y2,GS,HS)
    U=(U1-I1*A12*U2).col_join(U2)
    V=(V1-V2*A21*I1).row_join(V2)
    return d1*d2,U,V

for n,r in ((2,1),(3,2),(5,1),(5,2),(5,3),(7,3),(8,4),(9,5),(6,6)):
    # Distinct, separated rational nodes.
    x=[-2+S.Rational(i+1,n+1) for i in range(n)]
    y=[1+S.Rational(i+1,n+2) for i in range(n)]
    for fixed in (True,False):
        H=onehot(n,r) if fixed else randmat(n,r)
        G=randmat(n,r)
        for _ in range(100):
            A=structured(x,y,G,H)
            if all(A[:i,:i].det()!=0 for i in range(1,n+1)): break
            G=randmat(n,r)
            if not fixed: H=randmat(n,r)
        else: raise AssertionError('could not choose generic test inputs')
        check('original Sylvester displacement',diag(x)*A-A*diag(y)==G*H.T)
        d,U,V=recursive(x,y,G,H)
        I=A.inv()
        check('recursive determinant',d==A.det())
        check('recursive left inverse generator',U==I*G)
        check('recursive right inverse generator',V==H.T*I)
        check('inverse diagonal readout',sum(-(U.row(i)*V.col(i))[0]/(y[i]-x[i]) for i in range(n))==trace(I))
        check('compressed inverse reconstruction',structured(y,x,-U,V.T)==I)

# Cauchy formula, small-width edge cases, and exponent constants.
for n in range(2,8):
    x=[-S.Rational(i+1,n+1)-1 for i in range(n)]; y=[1+S.Rational(i+1,n+1) for i in range(n)]
    C=structured(x,y,S.ones(n,1),S.ones(n,1)); I=C.inv()
    check('Cauchy cofactor nonzero',all(I[i,i]!=0 for i in range(n)))
for n in range(3,100):
    for r in range(3,n+1):
        check('rounding inequalities',2*r*(n//r)>=n and 5*(r//3)>=r)

print(json.dumps({'status':'PASS','checks':sum(checks.values()),'by_category':checks,
                  'limitations':'Finite exact algebra checks only. No border-rank membership computation, good-node certificate, fast algorithm benchmark, or formalization.'}, indent=2))
