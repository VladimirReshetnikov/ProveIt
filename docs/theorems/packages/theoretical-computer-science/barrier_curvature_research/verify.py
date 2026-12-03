#!/usr/bin/env python3
"""Finite exact checks for paper.tex; no fast matrix multiplication oracle used."""
from fractions import Fraction as F
from random import Random
from math import comb

rng = Random(20261202)
checks = {}

def check(label, condition):
    if not condition:
        raise AssertionError(label)
    checks[label] = checks.get(label, 0) + 1

def zeros(n,m): return [[0 for _ in range(m)] for _ in range(n)]
def eye(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def rand(n,m): return [[rng.randint(-3,3) for _ in range(m)] for _ in range(n)]
def trans(A): return [list(x) for x in zip(*A)]
def add(A,B): return [[a+b for a,b in zip(ar,br)] for ar,br in zip(A,B)]
def scale(A,c): return [[c*x for x in row] for row in A]
def mul(A,B):
    Bt=trans(B)
    return [[sum(x*y for x,y in zip(a,b)) for b in Bt] for a in A]
def tr(A): return sum(A[i][i] for i in range(len(A)))
def sym(n):
    A=rand(n,n)
    return add(A,trans(A))
def product(*args):
    A=args[0]
    for B in args[1:]: A=mul(A,B)
    return A

def inv(A):
    n=len(A); B=[[F(x) for x in a+b] for a,b in zip(A,eye(n))]
    for i in range(n):
        j=next(j for j in range(i,n) if B[j][i]); B[i],B[j]=B[j],B[i]
        q=B[i][i]; B[i]=[x/q for x in B[i]]
        for j in range(n):
            if j!=i:
                q=B[j][i]; B[j]=[x-q*y for x,y in zip(B[j],B[i])]
    return [row[n:] for row in B]

def put(A,B,row,col):
    for i,b in enumerate(B): A[row+i][col:col+len(b)]=b[:]

def block(A,row,col,n,m): return [a[col:col+m] for a in A[row:row+n]]

def p_mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def coeff(xs,ys,k):
    """Exact Lagrange interpolation coefficient."""
    total=F(0)
    for i,x in enumerate(xs):
        p=[F(1)]; den=F(1)
        for j,y in enumerate(xs):
            if i!=j: p=p_mul(p,[-F(y),F(1)]); den*=x-y
        total += F(ys[i])*p[k]/den
    return total

def dualmul(A,B):
    a,da=A; b,db=B
    return mul(a,b),add(mul(da,b),mul(a,db))
def dualpow(A,k):
    n=len(A[0]); P=eye(n),zeros(n,n)
    for _ in range(k): P=dualmul(P,A)
    return P

def hess(Q,As): return [[tr(product(Q,A,Q,B)) for B in As] for A in As]
def hessjet(Q0,Q1,As):
    H=hess(Q0,As)
    dH=[[tr(product(Q1,A,Q0,B))+tr(product(Q0,A,Q1,B)) for B in As] for A in As]
    return H,dH

def mom(H,k):
    P=eye(len(H))
    for _ in range(k): P=mul(P,H)
    return tr(P)

def omega(*a):
    x,y,z=sorted(map(F,a),reverse=True)
    return x+y+(max(F(0),(x+y)*z-x*y)**2/(4*x*y*z) if z else 0)

def phase_tests():
    for j in range(401):
        p=F(j,40); a=2+p+1/(4*(1+p)); g=2+p+p*p/8 if p<=4 else 2*p
        d=2+p+p*p/8 if p<=2 else 2+p+1/p
        check('wide exponent', a==omega(1,1,1+p))
        check('full Gram exponent', g==omega(p,2,p))
        check('dual Gram exponent', d==omega(min(p,2),max(p,2),min(p,2)))
        check('full phase',max(a,g)==(a if p<=1 else g))
        check('moment phase',max(a,d)==(a if p<=1 else d))
        check('crossover and separation',(max(a,g)==max(a,d))==(p<=2))
        check('action separation',(max(F(9,4),2+p)<a)==(p>0))

def upper_and_normalization_tests():
    for _ in range(12):
        n=3; r=4
        S=eye(n)
        for i in range(n):
            for j in range(i): S[i][j]=rng.randint(-2,2)
        M0=mul(S,trans(S)); Q0=inv(M0)
        D=sym(n); B=[sym(n) for _ in range(r)]; A0=[sym(n) for _ in range(r)]
        M1=product(S,D,trans(S)); Q1=scale(product(Q0,M1,Q0),-1)
        H=hess(Q0,A0)
        V=trans([[x for row in mul(Q0,A) for x in row] for A in A0])
        PV=[V[(j%n)*n+j//n] for j in range(n*n)]
        check('Hessian Gram with transpose permutation',H==mul(trans(V),PV))
        G=mul(V,trans(PV))
        for k in range(1,5): check('dual Gram trace identity',mom(H,k)==mom(G,k))
        v=rand(r,1); Bv=zeros(n,n)
        for i in range(r): Bv=add(Bv,scale(A0[i],v[i][0]))
        check('matrix-free action',mul(H,v)==[[tr(product(A,Q0,Bv,Q0))] for A in A0])
        reference=hessjet(eye(n),scale(D,-1),B)
        # The top coefficient in u of the t^0/t^1 moments at a general base.
        for k in range(1,5):
            us=list(range(2*k+1)); vals=[[],[]]
            for u in us:
                As=[add(A,scale(product(S,C,trans(S)),u)) for A,C in zip(A0,B)]
                J=dualpow(hessjet(Q0,Q1,As),k)
                for j in (0,1): vals[j].append(tr(J[j]))
            R=dualpow(reference,k)
            for j in (0,1): check('arbitrary-base top jet',coeff(us,vals[j],2*k)==tr(R[j]))

def trace_anchor_tests():
    for _ in range(10):
        m=2; r=3; n=3*m+r
        X=rand(m,m); Ys=[rand(m,m) for _ in range(r)]; Zs=[rand(m,m) for _ in range(r)]
        D=zeros(n,n); put(D,X,0,m); put(D,trans(X),m,0)
        Bs=[]; anchors=[]
        for i,(Y,Z) in enumerate(zip(Ys,Zs)):
            B=zeros(n,n); put(B,Y,m,2*m); put(B,trans(Y),2*m,m)
            put(B,Z,0,2*m); put(B,trans(Z),2*m,0); Bs.append(B)
            A=zeros(n,n); A[3*m+i][3*m+i]=1; anchors.append(A)
        expected=-4*sum(tr(product(X,Y,trans(Z))) for Y,Z in zip(Ys,Zs))
        H,dH=hessjet(eye(n),scale(D,-1),Bs)
        check('three-block cubic sign',tr(dH)==expected)
        # Each Z derivative is exactly -4 XY, checked by unit differences.
        for i in range(r):
            XY=mul(X,Ys[i]); base=expected
            for a in range(m):
                for b in range(m):
                    Z=[row[:] for row in Zs[i]]; Z[a][b]+=1
                    B=[row[:] for row in Bs[i]]; put(B,Z,0,2*m); put(B,trans(Z),2*m,0)
                    As=Bs[:]; As[i]=B
                    check('cubic readout',tr(hessjet(eye(n),scale(D,-1),As)[1])-base==-4*XY[a][b])
        for k in range(2,6):
            zs=[j*j for j in range(k+1)]; vals=[]
            for j in range(k+1):
                As=[add(B,scale(C,j)) for B,C in zip(Bs,anchors)]
                J=hessjet(eye(n),scale(D,-1),As)
                check('orthogonal Hessian anchor',J==(add(H,scale(eye(r),j*j)),dH))
                vals.append(tr(dualpow(J,k)[1]))
            check('moment-to-trace jet interpolation',coeff(zs,vals,k-1)==k*expected)

def gram_tests():
    for _ in range(14):
        h=2; ell=3; X=rand(h,ell); Y=rand(ell,h)
        W=zeros(h+ell,2*h); put(W,eye(h),0,0); put(W,trans(X),h,0); put(W,Y,h,h)
        G=mul(trans(W),W); XY=mul(X,Y)
        check('cross Gram product',block(G,0,h,h,h)==XY)
        check('quartic anchored gradient formula',block(mul(W,G),0,h,h,h)==XY)
        for i in range(h):
            for j in range(h):
                vals=[]
                for a in range(5):
                    Z=[row[:] for row in W]; Z[i][h+j]=a
                    vals.append(mom(mul(trans(Z),Z),2))
                check('quartic gradient by exact interpolation',coeff(range(5),vals,1)==4*XY[i][j])
        # Shift on smaller Gram side, both orientations.
        for Z in [W,trans(W)]:
            if len(Z)<len(Z[0]): Z=trans(Z)
            L,S=len(Z),len(Z[0]); G0=mul(trans(Z),Z)
            for k in range(2,6):
                vals=[]; zs=[a*a for a in range(k+1)]
                for a in range(k+1):
                    Z1=Z+scale(eye(S),a)
                    vals.append(mom(mul(trans(Z1),Z1),k))
                check('moment-to-quartic interpolation',coeff(zs,vals,k-2)==comb(k,2)*mom(G0,2))

if __name__=='__main__':
    phase_tests(); upper_and_normalization_tests(); trace_anchor_tests(); gram_tests()
    for label,count in checks.items(): print(f'{label}: {count} passed')
    print(f'TOTAL: {sum(checks.values())} exact finite checks passed')
    print('These checks verify identities only, not the imported exponent or asymptotic runtime.')
