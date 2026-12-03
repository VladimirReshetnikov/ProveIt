#!/usr/bin/env python3
"""Exact finite checks of the new reductions, not of their asymptotic costs.

The structured nullspace oracle is replaced by SymPy's dense exact nullspace.
This is deliberately independent of the external polynomial-matrix algorithm.
"""
from collections import Counter
from fractions import Fraction
import json
from random import Random
from pathlib import Path
import sympy as sp

rng = Random(20261203)
counts = Counter()
ranks = Counter()
checks = 0


def check(ok, label):
    global checks
    if not bool(ok):
        raise AssertionError(label)
    checks += 1
    counts[label] += 1


def rand(m,n,lo=-3,hi=3):
    return sp.Matrix(m,n,lambda i,j: rng.randint(lo,hi))


def nodes(start,n):
    return list(range(start,start+n))


def cau(x,y):
    return sp.Matrix(len(x),len(y),lambda i,j: sp.Rational(1,x[i]-y[j]))


def dmat(x):
    return sp.diag(*x)


def disp(A,x,y):
    return dmat(x)*A-A*dmat(y)


def recover(G,H,x,y):
    return cau(x,y).multiply_elementwise(G*H.T)


def block(rows):
    return sp.Matrix.vstack(*(sp.Matrix.hstack(*line) for line in rows))


def independent_pinv(A):
    # Full-column/full-row factorization from exact row-reduction, then the
    # textbook rank-factorization formula (not the augmented-system route).
    if not any(A):
        return sp.zeros(A.cols,A.rows)
    R,piv = A.rref()
    t = len(piv)
    C = A[:,list(piv)]
    D = R[:t,:]
    check(C*D == A, 'independent rank factorization')
    return D.T*(D*D.T).inv()*(C.T*C).inv()*C.T


def check_penrose(A,B):
    check(A*B*A == A,'Penrose ABA')
    check(B*A*B == B,'Penrose BAB')
    check((A*B).T == A*B,'Penrose AB symmetric')
    check((B*A).T == B*A,'Penrose BA symmetric')


def embedded_factor(local, sizes, index):
    return sp.Matrix.vstack(*(local if i==index else sp.zeros(s,local.cols)
                              for i,s in enumerate(sizes)))


def horizontal(*mats):
    return sp.Matrix.hstack(*mats)


def batch(A,G,H,x,y,F,reference):
    """Reference graph-of-solutions extraction with the full dense oracle."""
    m,n = A.shape
    k = F.cols
    r = G.cols
    w = nodes(100,k)
    oldrow = x+y+y
    oldcol = y+x+x+w
    rb = [m,n,n]
    cb = [n,m,m,k]
    K = block([[A,sp.eye(m),sp.zeros(m,m),-F],
               [sp.zeros(n,n),A.T,sp.zeros(n,m),sp.zeros(n,k)],
               [sp.eye(n),sp.zeros(n,m),-A.T,sp.zeros(n,k)]])
    # Width <= 3r+k; explicit embedded generator blocks.
    U = horizontal(embedded_factor(G,rb,0),
                   embedded_factor(-H,rb,1),
                   embedded_factor(H,rb,2),
                   embedded_factor(-dmat(x)*F+F*dmat(w),rb,0))
    V = horizontal(embedded_factor(H,cb,0),
                   embedded_factor(G,cb,1),
                   embedded_factor(G,cb,2),
                   embedded_factor(sp.eye(k),cb,3))
    check(U.cols==3*r+k,'KKT generator width')
    check(disp(K,oldrow,oldcol)==U*V.T,'KKT repeated-label displacement')
    a1=nodes(200,m); a2=nodes(300,n); a3=nodes(400,n)
    b1=nodes(500,n); b2=nodes(600,m); b3=nodes(700,m)
    newrow=a1+a2+a3; newcol=b1+b2+b3+w
    check(len(set(newrow+newcol))==len(newrow+newcol),'fresh labels')
    L=sp.diag(cau(a1,x),cau(a2,y),cau(a3,y))
    R=sp.diag(cau(y,b1),cau(x,b2),cau(x,b3),sp.eye(k))
    UL=horizontal(*(embedded_factor(sp.ones(s,1),rb,i) for i,s in enumerate(rb)))
    VL=UL
    UR=horizontal(*(embedded_factor(sp.ones(s,1),cb,i) for i,s in enumerate(cb[:3])))
    VR=UR
    check(disp(L,newrow,oldrow)==UL*VL.T,'left block transform width')
    check(disp(R,oldcol,newcol)==UR*VR.T,'right block transform width')
    Khat=L*K*R
    Uhat=horizontal(UL,L*U,L*K*UR)
    Vhat=horizontal(R.T*K.T*VL,R.T*V,VR)
    check(Uhat.cols==3*r+k+6,'reconstructible generator width')
    check(disp(Khat,newrow,newcol)==Uhat*Vhat.T,'transformed generator product rule')
    check(recover(Uhat,Vhat,newrow,newcol)==Khat,'reconstructible transformed matrix')
    # Dense exact nullspace substitutes for the mosaic basis returned by KN.
    basis=Khat.nullspace()
    Z=horizontal(*basis)
    d=Z.cols
    check(Khat*Z==sp.zeros(Khat.rows,d),'nullspace oracle check')
    # Scramble the chosen basis by an invertible unimodular matrix; the
    # projected columns need not be the first k, even in a singular system.
    if d>1:
        # Use two shear factors to ensure nonsingularity even when d=2.
        Tmix=sp.eye(d); Tmix[0,d-1]=2
        Tmix2=sp.eye(d); Tmix2[d-1,0]=1
        Z=Z*Tmix*Tmix2
    Zt=Z[-k:,:]
    _,piv=Zt.rref()
    check(len(piv)==k,'surjective RHS projection')
    J=list(piv)
    T=Zt[:,J]
    thin=R*Z[:,J]
    check(K*thin==sp.zeros(K.rows,k),'lifted thin basis in kernel')
    check(thin[-k:,:]==T,'unchanged RHS coordinates')
    Uout=thin[:n,:]*T.inv()
    Eout=thin[n:n+m,:]*T.inv()
    check(Uout==reference*F,'thin solution extraction')
    check(Eout==(sp.eye(m)-A*reference)*F,'thin residual extraction')
    check(A*Uout+Eout==F,'least-squares decomposition')
    check(A.T*Eout==sp.zeros(n,k),'residual orthogonality')
    check(reference*A*Uout==Uout,'minimum-norm constraint')
    return Uout,Eout


def run_case(A,G,H,x,y,tag,k=None):
    m,n=A.shape;r=G.cols
    ranks[(tag,A.rank())]+=1
    check(disp(A,x,y)==G*H.T,'input displacement')
    check(recover(G,H,x,y)==A,'input reconstruction')
    B=independent_pinv(A)
    check_penrose(A,B)
    if k is None:k=max(1,min(r,2))
    F=rand(m,k)
    batch(A,G,H,x,y,F,B)
    # Four calls of the actual proposed compressed-pseudoinverse algorithm.
    U,S=batch(A,G,H,x,y,G,B)
    V,T=batch(A.T,-H,G,y,x,H,B.T)
    V2,_=batch(A.T,-H,G,y,x,U,B.T)
    U2,_=batch(A,G,H,x,y,V,B)
    L=horizontal(-U,-T,-U2)
    R=horizontal(V,V2,S)
    check(L.cols==3*r and R.cols==3*r,'reverse generator width')
    check(disp(B,y,x)==L*R.T,'constructed reverse displacement')
    check(recover(L,R,y,x)==B,'constructed reverse pseudoinverse')
    check((L*R.T).rank()<=3*(G*H.T).rank(),'rank bound 3 times displacement rank')
    P=A*B;Q=B*A;E=G*H.T
    check(disp(B,y,x)==-B*E*B-(sp.eye(n)-Q)*E.T*B.T*B-B*B.T*E.T*(sp.eye(m)-P),
          'Moore-Penrose displacement identity')
    W=rand(n,k)
    check(sp.trace(W.T*(B*F))==sp.trace(W.T*recover(L,R,y,x)*F),'scalar pairing')


def inputs():
    # Includes one-row/one-column, zero, rectangular, full rank,
    # support-deficient and genuinely dense rank-deficient examples.
    for m,n,r in [(1,1,1),(1,4,1),(4,1,1),(2,3,1),(3,2,1),
                  (3,3,2),(4,4,1),(4,4,2),(4,5,2),(5,4,2),(5,6,3),(6,5,3)]:
        x=nodes(-30,m);y=nodes(10,n)
        G=rand(m,r);H=rand(n,r)
        yield recover(G,H,x,y),G,H,x,y,'generic',None
        G=G.copy();G[0,:]=sp.zeros(1,r)
        if n>1:
            H=H.copy();H[n-1,:]=sp.zeros(1,r)
        yield recover(G,H,x,y),G,H,x,y,'support-deficient',None
        G=sp.zeros(m,r)
        yield recover(G,H,x,y),G,H,x,y,'zero',None
    for m,n,t in [(3,3,1),(4,4,1),(4,5,1),(5,4,1),(5,6,2),(6,5,2),(6,6,2)]:
        x=nodes(-20,m);y=nodes(20,n)
        C=rand(m,t,1,4);D=rand(n,t,1,4)
        A=C*D.T
        G=horizontal(dmat(x)*C,-C)
        H=horizontal(D,dmat(y)*D)
        check(A.rank()<min(m,n) and all(A),'dense truly deficient input')
        yield A,G,H,x,y,'dense rank-deficient',None


def gadget_tests():
    for q in range(1,6):
        for s in range(1,q+1):
            x1=nodes(-60,q);x2=nodes(-40,q)
            y1=nodes(20,q);y2=nodes(40,q)
            z=2
            x=x1+x2+nodes(-10,z);y=y1+y2+nodes(60,z)
            X=rand(q,s);Y=rand(q,s)
            M=recover(X,Y,x1,y2)
            C1=cau(x1,y1);C2=cau(x2,y2)
            rb=[q,q,z];cb=rb
            A=block([[C1,-M,sp.zeros(q,z)],[sp.zeros(q,q),C2,sp.zeros(q,z)],
                     [sp.zeros(z,q),sp.zeros(z,q),sp.zeros(z,z)]])
            G=horizontal(embedded_factor(sp.ones(q,1),rb,0),
                         embedded_factor(sp.ones(q,1),rb,1),
                         embedded_factor(-X,rb,0))
            H=horizontal(embedded_factor(sp.ones(q,1),cb,0),
                         embedded_factor(sp.ones(q,1),cb,1),
                         embedded_factor(Y,cb,1))
            check(recover(G,H,x,y)==A,'triangular gadget generator')
            B=independent_pinv(A)
            check(A.rank()==2*q,'gadget fixed ordinary rank')
            check_penrose(A,B)
            B12=B[:q,q:2*q]
            check(C1*B12*C2==M,'gadget inverse block')
            check(disp(C1*B12*C2,x1,y2)==X*Y.T,'rectangular multiplication decoding')
            U=rand(q,s);V=rand(q,s)
            F=sp.Matrix.vstack(sp.zeros(q,s),C2*U,sp.zeros(z,s))
            W=sp.Matrix.vstack(C1.T*V,sp.zeros(q,s),sp.zeros(z,s))
            check(sp.trace(W.T*B*F)==sp.trace(V.T*M*U),'scalar gadget decoding')


def mosaic_tests():
    # Test the exact entry-access and thin selection used on the imported
    # mosaic basis. These synthetic arrays are not claimed to be solver outputs.
    for b in range(3,13):
        z=list(range(1,b+1))
        p1=[1+v for v in z];p2=[2+v*v for v in z]
        t1=b//2;t2=b-t1
        M=horizontal(sp.Matrix(b,t1,lambda i,h:p1[i]*z[i]**h),
                     sp.Matrix(b,t2,lambda i,h:p2[i]*z[i]**h))
        for k in range(1,min(4,b)+1):
            row_indices=list(range(b-k,b))
            T=sp.Matrix(k,b,lambda i,j: (p1[row_indices[i]]*z[row_indices[i]]**j if j<t1
                                         else p2[row_indices[i]]*z[row_indices[i]]**(j-t1)))
            check(T==M[-k:,:],'mosaic restricted row materialization')
            _,piv=T.rref()
            if len(piv)==k:
                cols=list(piv)
                thin=sp.Matrix(b,k,lambda i,j:(p1[i]*z[i]**cols[j] if cols[j]<t1 else
                                               p2[i]*z[i]**(cols[j]-t1)))
                check(thin==M[:,cols],'mosaic selected columns')
                check((thin*T[:,cols].inv())[-k:,:]==sp.eye(k),'mosaic thin normalized projection')


def exponent_tests():
    def omega(a,b,c):
        x,y,z=sorted([a,b,c],reverse=True)
        if z==0:return x+y
        return x+y+max(0,(x+y)*z-x*y)**2/(4*x*y*z)
    for i in range(1001):
        a=Fraction(i,1000)
        C=1+Fraction(5,4)*a
        D=Fraction(2) if a<=Fraction(1,2) else 1+a+1/(4*a)
        check(omega(Fraction(1),a,Fraction(1))==D,'rectangular phase formula')
        check(D>=C,'dense reconstruction dominates compression')
        if a>0:
            check(C>1+a,'scalar exceeds input exponent')
        if a>Fraction(1,2):
            check(D>2,'strict dense lower regime')
            check(D-C==(1-a*a)/(4*a),'dense minus compressed identity')


def main():
    cases=0
    for A,G,H,x,y,tag,k in inputs():
        run_case(A,G,H,x,y,tag,k)
        cases+=1
    gadget_tests()
    mosaic_tests()
    exponent_tests()
    report={
        'status':'PASS','seed':20261203,'sympy_version':sp.__version__,
        'matrix_cases':cases,'exact_assertions':checks,
        'ordinary_rank_cases':{f'{t}, rank {r}':v for (t,r),v in sorted(ranks.items())},
        'assertions_by_category':dict(sorted(counts.items())),
        'scope':'Dense exact reference nullspaces and rational arithmetic; not a fast solver, a proof assistant, or a benchmark.'
    }
    print(json.dumps(report,indent=2))


if __name__=='__main__':
    main()
