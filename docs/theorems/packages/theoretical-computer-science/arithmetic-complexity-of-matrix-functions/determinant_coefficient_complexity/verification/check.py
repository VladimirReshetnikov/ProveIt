#!/usr/bin/env python3
"""Exact finite-field checks of the algebraic reductions, not of Input R.

Only Python's standard library is required. Polynomials are represented by
sparse dictionaries (t-degree, mask)-> coefficient. Mask bits correspond to
square-zero variables x,y,z, so mask 7 extracts precisely the (1,1,1) term.
"""
from itertools import permutations
from fractions import Fraction as Q
from random import Random

rng = Random(20261202)
checks = 0

def require(ok, label):
    global checks
    assert ok, label
    checks += 1

class Ring:
    def __init__(self, p, d): self.p, self.d = p, d
    def elt(self, c=0, t=0, mask=0):
        return {(t,mask): c % self.p} if c % self.p and t <= self.d else {}
    def add(self, a, b):
        out = dict(a)
        for k,v in b.items():
            x = (out.get(k,0)+v)%self.p
            if x: out[k]=x
            else: out.pop(k,None)
        return out
    def neg(self,a): return {k:(-v)%self.p for k,v in a.items()}
    def sub(self,a,b): return self.add(a,self.neg(b))
    def mul(self,a,b):
        out={}
        for (i,s),v in a.items():
            for (j,t),w in b.items():
                if i+j<=self.d and not s&t:
                    k=(i+j,s|t); x=(out.get(k,0)+v*w)%self.p
                    if x: out[k]=x
                    else: out.pop(k,None)
        return out
    def rand(self,lo=0,hi=None,mask=0):
        if hi is None: hi=self.d
        return {(i,mask):v for i in range(lo,hi+1) if (v:=rng.randrange(self.p))}
    def mark(self,a,mask):
        return {(i,s|mask):v for (i,s),v in a.items() if not s&mask}
    def inv(self,a):
        assert a.get((0,0),0)==1 and all(i>0 for i,s in a if (i,s)!=(0,0))
        # Newton doubles precision; full-precision ring multiplication here.
        v=self.elt(1); h=1
        while h<=self.d:
            v=self.sub(self.add(v,v),self.mul(a,self.mul(v,v))); h*=2
        return v
    def total(self,items):
        s={}
        for a in items:s=self.add(s,a)
        return s

def zero(n,m): return [[{} for _ in range(m)] for _ in range(n)]
def eye(R,n): return [[R.elt(int(i==j)) for j in range(n)] for i in range(n)]
def randmat(R,n,m,lo=1,hi=None,mask=0):
    return [[R.rand(lo,hi,mask) for _ in range(m)] for _ in range(n)]
def transpose(A): return [list(row) for row in zip(*A)]
def matadd(R,A,B): return [[R.add(x,y) for x,y in zip(a,b)] for a,b in zip(A,B)]
def matneg(R,A): return [[R.neg(x) for x in a] for a in A]
def matsub(R,A,B): return matadd(R,A,matneg(R,B))
def matmul(R,A,B):
    return [[R.total(R.mul(A[i][k],B[k][j]) for k in range(len(B)))
             for j in range(len(B[0]))] for i in range(len(A))]
def trace(R,A): return R.total(A[i][i] for i in range(len(A)))
def det(R,A):
    n=len(A); out={}
    for perm in permutations(range(n)):
        x=R.elt(1)
        for i,j in enumerate(perm):
            x=R.mul(x,A[i][j])
            if not x:break
        if sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))%2:
            x=R.neg(x)
        out=R.add(out,x)
    return out

def block_cycle(R,A,B,C,symmetric=False):
    p,q,r=len(A),len(B),len(C); n=p+q+r; H=eye(R,n)
    for block,i0,j0 in ((A,0,p),(B,p,p+q),(C,p+q,0)):
        for i,row in enumerate(block):
            for j,x in enumerate(row):
                H[i0+i][j0+j]=x
                if symmetric:H[j0+j][i0+i]=x
    return H

def cut(A,i0,i1,j0,j1):return [a[j0:j1] for a in A[i0:i1]]
def inverse_det(R,U):
    n=len(U)
    if n==1:return [[R.inv(U[0][0])]],U[0][0]
    h=n//2
    P,Qb,Rb,S=cut(U,0,h,0,h),cut(U,0,h,h,n),cut(U,h,n,0,h),cut(U,h,n,h,n)
    Pi,Dp=inverse_det(R,P)
    L=matmul(R,Pi,Qb); J=matmul(R,Rb,Pi)
    V=matsub(R,S,matmul(R,J,Qb)); Vi,Dv=inverse_det(R,V)
    W=matmul(R,L,Vi); Z=matmul(R,Vi,J)
    Tl=matadd(R,Pi,matmul(R,W,J))
    Tr=matneg(R,W); Bl=matneg(R,Z)
    return [a+b for a,b in zip(Tl,Tr)]+[a+b for a,b in zip(Bl,Vi)],R.mul(Dp,Dv)

def coeff(a,i,mask=0):return a.get((i,mask),0)

def interpolate(R,points,values):
    out={}
    for j,x in enumerate(points):
        L=R.elt(1); denom=1
        for i,y in enumerate(points):
            if i!=j:
                L=R.mul(L,R.add(R.elt(1,1),R.elt(-y)))
                denom=denom*(x-y)%R.p
        out=R.add(out,R.mul(R.elt(values[j]*pow(denom,-1,R.p)),L))
    return out

def evalpoly(R,f,x):return sum(v*pow(x,i,R.p) for (i,s),v in f.items() if s==0)%R.p

def evalmat(R,M,x):return [[R.elt(evalpoly(R,f,x)) for f in row] for row in M]

for prime in (2,3,5,7,11):
    # Independently expand determinants, including unequal block dimensions.
    for shape in ((1,1,1),(1,2,2),(2,2,2)):
        p,q,r=shape
        for d in (3,4,6):
            R=Ring(prime,d)
            A,B,C=randmat(R,p,q),randmat(R,q,r),randmat(R,r,p)
            H=block_cycle(R,A,B,C)
            ABC=matmul(R,matmul(R,A,B),C)
            require(det(R,H)==det(R,matadd(R,eye(R,p),ABC)),('directed determinant',prime,shape,d))
            # x,y,z nilpotent marking isolates the cubic component exactly.
            AA=[[R.mark(f,1) for f in row] for row in A]
            BB=[[R.mark(f,2) for f in row] for row in B]
            CC=[[R.mark(f,4) for f in row] for row in C]
            tr=trace(R,ABC)
            for symmetric in (False,True):
                v=det(R,block_cycle(R,AA,BB,CC,symmetric))
                fac=2 if symmetric else 1
                require(all(coeff(v,i,7)==fac*coeff(tr,i)%prime for i in range(d+1)),('triangle component',prime,shape,d,symmetric))
    # Pairing construction; verify whole linear-in-C part by nilpotent C.
    for d in range(3,11):
        R=Ring(prime,d); p=q=r=1 if d%2 else 2
        for k in (0,d//2,d-1):
            m=min((d-1)//2,(d-k+1)//2)
            require(m>=1 and 4*m>=d-k,('prefix m',d,k))
            A,B=randmat(R,p,q,1,m),randmat(R,q,r,1,m)
            P=matmul(R,A,B)
            C=randmat(R,r,p,d-2*m,d-2)
            Cdual=[[R.mark(f,4) for f in row] for row in C]
            val=det(R,block_cycle(R,A,B,Cdual))
            expected=trace(R,matmul(R,P,C))
            # Independent coefficient pairing: for t^d use reversed exponents.
            pairing=0
            for ell in range(2*m-1):
                for i in range(p):
                    for j in range(r):
                        pairing+=coeff(P[i][j],ell+2)*coeff(C[j][i],d-2-ell)
            require(coeff(val,d,4)==coeff(expected,d)==pairing%prime,('reversed coefficient pairing',prime,d,k))
            whole=det(R,block_cycle(R,A,B,C))
            require(all(coeff(whole,j)==0 for j in range(1,k+1)),('flat prefix',prime,d,k))
    # Newton/Schur recursion compared to direct permutation expansion.
    for n in range(1,6):
        for d in (2,3,5):
            R=Ring(prime,d); U=matadd(R,eye(R,n),randmat(R,n,n))
            V,D=inverse_det(R,U)
            require(matmul(R,U,V)==eye(R,n)==matmul(R,V,U),('inverse',prime,n,d))
            require(D==det(R,U),('Schur determinant',prime,n,d))
            # First and second coefficient formulas, including char 2.
            tr1=sum(coeff(U[i][i],1) for i in range(n))%prime
            tr2=sum(coeff(U[i][i],2) for i in range(n))
            tr2+=sum(coeff(U[i][i],1)*coeff(U[j][j],1)-coeff(U[i][j],1)*coeff(U[j][i],1) for i in range(n) for j in range(i+1,n))
            require(coeff(D,1)==tr1 and coeff(D,2)==tr2%prime,('first two orders',prime,n,d))
    # Interpolate independently chosen matrix inputs, then evaluate convolution.
    for m in range(1,min(prime,5)+1):
        R=Ring(prime,2*m-2); points=list(range(m)); p,q,r=2,3,2
        X=[randmat(R,p,q,0,0) for _ in points]; Y=[randmat(R,q,r,0,0) for _ in points]
        a=[[interpolate(R,points,[coeff(X[h][i][j],0) for h in range(m)]) for j in range(q)] for i in range(p)]
        b=[[interpolate(R,points,[coeff(Y[h][i][j],0) for h in range(m)]) for j in range(r)] for i in range(q)]
        P=matmul(R,a,b)
        for h,x in enumerate(points):
            require(evalmat(R,a,x)==X[h] and evalmat(R,b,x)==Y[h],('Lagrange',prime,m,h))
            require(evalmat(R,P,x)==matmul(R,X[h],Y[h]),('independent products',prime,m,h))

def omega(a,b,c):
    x,y,z=sorted((Q(a),Q(b),Q(c)),reverse=True)
    return x+y+max(Q(0),(x+y)*z-x*y)**2/(4*x*y*z)
for a,b,c,v in ((1,1,Q(1,4),2),(1,1,Q(1,2),2),(1,1,Q(3,4),Q(25,12)),(1,1,1,Q(9,4)),(2,1,1,Q(25,8))):
    require(omega(a,b,c)==v,('exponent table',a,b,c))
print(f'PASS: {checks} exact checks over prime fields 2, 3, 5, 7, 11.')
print('Verified: directed block determinants; symmetric cubic components;')
print('reversed coefficient pairing; flat prefixes; Newton/Schur inversion and')
print('determinants; first two orders; Lagrange extraction; rational exponent table.')
print('These finite checks do not verify the imported matrix multiplication claims,')
print('establish mathematical novelty, or substitute for the written proofs.')
