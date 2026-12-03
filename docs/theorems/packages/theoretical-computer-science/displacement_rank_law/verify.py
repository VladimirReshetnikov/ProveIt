#!/usr/bin/env python3
"""Exact small-instance checks for paper.tex; not an asymptotic implementation.
Uses dense SymPy operations in place of the imported fast arithmetic backends.
The sketch-recovery routine never forms the unsketched chain product before
recovery, except for the explicitly documented cap fallback.
"""
import json
import random
from fractions import Fraction as F
from pathlib import Path
import sympy as s

rng = random.Random(20261203)
counts = {}

def check(name, condition):
    assert condition, name
    counts[name] = counts.get(name, 0) + 1

def mat(m,n):
    return s.Matrix(m,n,lambda i,j:rng.randint(-3,3))

def z(n):
    return s.Matrix(n,n,lambda i,j:int(i==j+1))

def delta(x):
    return x-z(x.rows)*x*z(x.cols).T

def undelta(y):
    x=s.zeros(y.rows,y.cols)
    for i in range(y.rows):
        for j in range(y.cols):
            x[i,j]=y[i,j]+(x[i-1,j-1] if i and j else 0)
    return x

def comm(x):
    return z(x.rows)*x-x*z(x.cols)

def prod(xs):
    p=xs[0]
    for x in xs[1:]: p=p*x
    return p

def rankfactor(x):
    g,h=x.rank_decomposition()
    return g,h.T

def wronskian(k,m,t):
    return s.Matrix(k,m,lambda i,j: s.factorial(j)//s.factorial(j-i)*t**(j-i) if j>=i else 0)

def embed_block_chain(fs,c):
    n=c.rows; Z=z(n); eye=s.eye(n)
    first=s.Matrix.hstack(fs[0],-Z*fs[0],-c,Z*c)
    mids=[s.diag(x,x,eye,eye) for x in fs[1:-1]]
    last=s.Matrix.vstack(fs[-1],fs[-1]*Z.T,eye,Z.T)
    return [first,*mids,last]

def left_sketch(fs,c,terms,l):
    result=s.zeros(l.rows,c.cols)
    for a,b in terms:
        start=l*a
        result += prod([start,*fs])*b-(start*c)*b
    return result

def right_sketch(fs,c,terms,r):
    result=s.zeros(c.rows,r.cols)
    for a,b in terms:
        tail=b*r
        q=tail
        for f in reversed(fs): q=f*q
        result += a*q-a*(c*tail)
    return result

def sketch_recover(fs,c,terms):
    m,d=c.shape
    sizes=[fs[0].rows]+[f.cols for f in fs]
    cap=min(sizes)
    ell=len(fs)
    allmats=[*fs,c,*[p for term in terms for p in term]]
    u=2+len(terms)+max(sizes)+sum(int(x)**2 for a in allmats for x in a)
    k=1
    while True:
        t=s.Integer(u)**(k*(k+2+2*ell+6)+1)
        l=left_sketch(fs,c,terms,wronskian(k,m,t))
        rank=l.rank()
        if rank<k or (k==cap and cap==min(m,d)):
            break
        if k==cap:
            # Explicit dense fallback for the small interior dimension case.
            E=prod(fs)-c
            y=sum((a*E*b for a,b in terms),s.zeros(m,d))
            return rankfactor(y),True
        k=min(2*k,cap)
    if rank==0: return (s.zeros(m,0),s.zeros(d,0)),False
    r=right_sketch(fs,c,terms,wronskian(k,d,t).T)
    check('left_right_sketch_rank',r.rank()==rank)
    J=list(l.rref()[1]); I=list(r.T.rref()[1])
    yc=right_sketch(fs,c,terms,s.eye(d)[:,J])
    yr=left_sketch(fs,c,terms,s.eye(m)[I,:])
    core=yc[I,:]
    check('skeleton_core_invertible',core.det()!=0)
    return (yc*core.inv(),yr.T),False

def make_embedding(n,m,k,U,V,W,D,lam):
    I=list(range(k)); J=list(range(k,k+m))
    L1=list(range(k+m,k+2*m)); L2=list(range(k+2*m,k+3*m))
    assert k+3*m<=n
    def put(x,rr,cc,b):
        for i,r in enumerate(rr):
            for j,c in enumerate(cc): x[r,c]=b[i,j]
    def cross(b):
        x=s.zeros(n); put(x,J,I,b); put(x,I,J,b.T); return x
    N1=s.zeros(n); N2=s.zeros(n); di=s.zeros(n)
    put(N1,J,L1,U); put(N1,I,L2,V.T)
    put(N2,L1,I,V); put(N2,L2,J,U.T); put(di,I,I,D)
    A=s.eye(n)+N1; B=s.eye(n)+N2
    C=(1-lam)*s.eye(n)+N1+N2+cross(W)-di
    E=lam*s.eye(n)+cross(U*V-W)+di
    return A,B,C,E,N1,N2,I,J

def schur_reference(x):
    """Exercise the boundary-preserving generator recursion with exact dense
    multiplication for the classical structured-application subroutine."""
    n=x.rows
    g,h=rankfactor(comm(x)); first=x[:,0]
    e1=s.eye(n)[:,0]; en=s.eye(n)[:,-1]
    check('commutator_to_stein',delta(x)==-g*h.T*z(n).T+first*e1.T)
    check('stein_to_commutator',comm(x)==-delta(x)*z(n)+z(n)*x*en*en.T)
    if n==1:
        return x[0,0],x.inv()
    a=(n+1)//2;b=n-a
    A=x[:a,:a]; B=x[:a,a:]; C=x[a:,:a]; D=x[a:,a:]
    ga=s.Matrix.hstack(g[:a,:],B[:,0]); ha=s.Matrix.hstack(h[:a,:],s.eye(a)[:,-1])
    check('leading_generator',ga*ha.T==comm(A))
    detA,ai=schur_reference(A)
    S=D-C*ai*B
    L=s.Matrix.hstack(-C*ai,s.eye(b)); M=s.Matrix.vstack(-ai*B,s.eye(b))
    gs=s.Matrix.hstack(L*g,-S[:,0]); hs=s.Matrix.hstack(M.T*h,(ai*B)[-1,:].T)
    check('schur_generator',gs*hs.T==comm(S))
    check('schur_first_column',S[:,0]==D[:,0]-C*ai*B[:,0])
    detS,si=schur_reference(S)
    def apply_inverse(rhs):
        y1=ai*rhs[:a,:]; y2=si*(rhs[a:,:]-C*y1)
        return s.Matrix.vstack(y1-ai*B*y2,y2)
    inv=apply_inverse(s.eye(n))
    gi=-apply_inverse(g); hi=inv.T*h
    check('inverse_generator',gi*hi.T==comm(inv))
    check('inverse_block_solve',inv*x==s.eye(n))
    check('determinant_recursion',detA*detS==x.det())
    return detA*detS,inv

def w(a,b,c):
    x,y,z=sorted([F(a),F(b),F(c)],reverse=True)
    return x+y+(max(F(0),(x+y)*z-x*y)**2/(4*x*y*z) if z else 0)

# Inverse displacement and implicit square-chain compiler.
for n in range(2,8):
    for ell in [2,3,4]:
        fs=[mat(n,n) for _ in range(ell)]; c=mat(n,n); E=prod(fs)-c
        check('square_chain_compiler',prod(embed_block_chain(fs,c))==delta(E))
        check('prefix_inverse',undelta(delta(E))==E)
        for k in [1,n//2,n]:
            check('prefix_column_recovery',undelta(delta(E)[:,:k])==E[:,:k])
# Heterogeneous recovery, with Stein and separated-node diagonal Sylvester.
for dims in [(5,4,6),(6,5,5,4),(5,2,6),(4,6,3,5)]:
    m,d=dims[0],dims[-1]
    fs=[mat(a,b) for a,b in zip(dims,dims[1:])]
    stein=[(s.eye(m),s.eye(d)),(-z(m),z(d).T)]
    x=s.diag(*range(1,m+1)); y=s.diag(*range(m+1,m+d+1))
    syl=[(x,s.eye(d)),(-s.eye(m),y)]
    for rank in [0,1,min(m,d,3)]:
        G,H=mat(m,rank),mat(d,rank); Y=G*H.T
        E=undelta(Y); c=prod(fs)-E
        (g,h),fallback=sketch_recover(fs,c,stein)
        check('heterogeneous_stein_recovery',g*h.T==Y)
        check('exact_generator_width',g.cols==Y.rank())
        check('heterogeneous_fallback_valid',not fallback or Y.rank()>=min(dims))
        # Scale by a common denominator, making the input integral.
        E=s.Matrix(m,d,lambda i,j:Y[i,j]/(x[i,i]-y[j,j]))
        scale=s.ilcm(*[v.q for v in E]) if m*d>1 else E[0,0].q
        E=scale*E; c=prod(fs)-E
        (g,h),_=sketch_recover(fs,c,syl)
        check('heterogeneous_cauchy_recovery',g*h.T==scale*Y)
# Positive definite hard family, determinant gradients and boundary recursion.
for k,m in [(1,2),(2,2),(2,3),(3,3)]:
    for trial in range(3):
        n=3*m+k+1
        U,V,W=mat(m,m),mat(m,k),mat(m,k)
        tmp=mat(k,k);D=tmp+tmp.T
        lam=16*(1+sum(v*v for x in [U,V,W,D] for v in x))
        A,B,C,E,N1,N2,I,J=make_embedding(n,m,k,U,V,W,D,lam)
        check('square_zero_factors',N1*N1==s.zeros(n) and N2*N2==s.zeros(n))
        check('invertible_factors',A.det()==1 and B.det()==1)
        check('spd_embedding',A*B-C==E)
        check('displacement_rank_bound',delta(E).rank()<=1+4*k)
        # Check the eigenvalue interval using exact Sylvester's criterion.
        low=E-s.Rational(3,4)*lam*s.eye(n)
        high=s.Rational(5,4)*lam*s.eye(n)-E
        check('conditioning_interval',all(low[:i,:i].det()>0 and high[:i,:i].det()>0 for i in range(1,n+1)))
        inv=E.inv(); T=inv[I,I]; R=inv[J,I]
        check('inverse_readout',W-lam*R*T.inv()==U*V)
        det=E.det()
        # Exact rank-one/rank-two derivative check using determinant lemma:
        # coefficient of t in det(E+t*Dvar) is det(E)*tr(E^-1*Dvar).
        for i,j in [(0,0),(m-1,k-1)]:
            perturb=s.zeros(n);perturb[J[i],I[j]]=perturb[I[j],J[i]]=-1
            check('det_gradient_W',det*s.trace(inv*perturb)==-2*det*R[i,j])
        for i in range(k):
            for j in range(i,k):
                perturb=s.zeros(n);perturb[I[i],I[j]]=perturb[I[j],I[i]]=1
                check('det_gradient_D',det*s.trace(inv*perturb)==(1 if i==j else 2)*det*T[i,j])
        _,_,_,E0,*_=make_embedding(n,m,k,U,V,W,s.zeros(k),lam)
        q=U*V-W
        check('frobenius_identity',sum(v*v for v in E0)==n*lam**2+2*sum(v*v for v in q))
        # Use a smaller principal block for the recursive audit.
        detrec,invrec=schur_reference(E[:k+m,:k+m])
        check('structured_recursion_final',detrec==E[:k+m,:k+m].det() and invrec==E[:k+m,:k+m].inv())
# Symbolic derivative check independent of Jacobi's formula on a tiny example.
a,b,c,d,t,u,v,L=s.symbols('a b c d t u v L')
P=s.Matrix([[a,b],[c,d]])*s.Matrix([t,u]); Q=P-s.Matrix([v,0]); Dvar=s.symbols('d0')
E=s.Matrix([[L+Dvar,Q[0],Q[1]],[Q[0],L,0],[Q[1],0,L]])
g=E.det();inv=E.inv()
check('symbolic_det_gradient_W',s.simplify(s.diff(g,v)+2*g*inv[1,0])==0)
check('symbolic_det_gradient_D',s.simplify(s.diff(g,Dvar)-g*inv[0,0])==0)
# Closed-form phase diagram, gaps and postprocessing exponent domination.
for j in range(101):
    rho=F(j,100); e=F(2) if rho<=F(1,2) else 1+rho+1/(4*rho)
    check('square_exponent_formula',w(1,1,rho)==e)
    check('skinny_exponent_formula',w(1,rho,rho)==1+rho+rho*rho/4)
    check('postprocessing_dominated',1+5*rho/4<=e)
    if F(1,2)<rho<1:
        check('strict_skinny_gap',e-w(1,rho,rho)==(1-rho**3)/(4*rho)>0)
result={'status':'PASS','seed':20261203,'sympy_version':s.__version__,'checks':counts,'total':sum(counts.values()),'scope':'Finite exact identity checks only; no empirical certification of asymptotic complexity or upstream exponent.'}
print(json.dumps(result,indent=2,sort_keys=True))
Path(__file__).with_name('verification.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
