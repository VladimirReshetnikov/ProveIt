#!/usr/bin/env python3
"""Finite exact checks of moment cancellation, Taylor orders, and DVR jet lifting.
No floating-point computations. Requires Python 3.10+, SymPy for matrix tests.
The evaluation at 1/2 tests series identities, not Ramsey-ness at an algebraic point.
"""
from fractions import Fraction as F
from math import factorial, prod
from random import Random
import sympy as sp


def barycentric(xs):
    return [F(1, prod(x-y for y in xs if y != x)) for x in xs]


def add(a,b):
    return [x+y for x,y in zip(a,b)]


def scale(a,c):
    return [c*x for x in a]


def mul(a,b):
    n=len(a)
    return [sum((a[j]*b[i-j] for j in range(i+1)), F(0)) for i in range(n)]


def divide(num,den,n):
    ans=[]
    for i in range(n):
        z = num[i] if i<len(num) else F(0)
        z -= sum((den[j]*ans[i-j] for j in range(1,min(i+1,len(den)))),F(0))
        ans.append(z/den[0])
    return ans


def moment_checks():
    t=F(1,2)
    for b in range(1,11):
        s=2*b
        xs=[i*i for i in range(1,s+1)]
        cs=barycentric(xs)
        moments=[sum((c*x**a for c,x in zip(cs,xs)),F(0)) for a in range(s)]
        assert moments==[F(0)]*(s-1)+[F(1)]
        assert sum(c>0 for c in cs)==sum(c<0 for c in cs)==b
        q=2*(s-1); n=q+1
        den=[1+t*t,2*t,F(1)]
        u=divide([1-t*t,-2*t,F(-1)],den,n)
        v=divide([2*t,F(2)],den,n)
        # Relative unit complex number z(t+h)/z(t) = re + i im.
        re=add(scale(u,u[0]),scale(v,v[0]))
        im=add(scale(v,u[0]),scale(u,-v[0]))
        assert re[0]==1 and im[0]==0
        pr=[F(1)]+[F(0)]*q; pi=[F(0)]*n
        diff=[F(0)]*n
        for c in cs:
            pr,pi=add(mul(pr,re),scale(mul(pi,im),-1)),add(mul(pr,im),mul(pi,re))
            diff=add(diff,scale(pr,c))
        lead=F((-1)**(s-1),factorial(q))*(2/(1+t*t))**q
        assert diff[:-1]==[F(0)]*q and diff[-1]==lead
        print(f"b={b:2d}, dimension={2*b:2d}: moments agree through {s-2:2d}, first failure order {q:2d}: PASS")
    for k in range(1,16):
        xs=[i*i for i in range(1,k+2)]; cs=barycentric(xs)
        assert all(sum(c*x**a for c,x in zip(cs,xs))==0 for a in range(k))
        assert sum(c*x**k for c,x in zip(cs,xs))==1
        assert max(sum(c>0 for c in cs),sum(c<0 for c in cs))==(k+2)//2
    print("All even orders 2 through 30: exact signed moment certificates PASS")


h=sp.Symbol('h')

def val(x):
    x=sp.cancel(x)
    if x==0: return float('inf')
    p,q=map(lambda y:sp.Poly(y,h),sp.fraction(x))
    return min(a[0] for a,c in p.terms())-min(a[0] for a,c in q.terms())


def local_kernel(M):
    """Diagonalize with local unit row/column operations, tracking right basis."""
    A=M.copy(); m,n=A.shape; V=sp.eye(n); r=0
    while r<min(m,n):
        opts=[(val(A[i,j]),i,j) for i in range(r,m) for j in range(r,n) if A[i,j]!=0]
        if not opts: break
        e,i,j=min(opts)
        A.row_swap(i,r); A.col_swap(j,r); V.col_swap(j,r)
        for i in range(r+1,m):
            c=sp.cancel(A[i,r]/A[r,r]); assert val(c)>=0
            for j in range(r,n): A[i,j]=sp.cancel(A[i,j]-c*A[r,j])
        for j in range(r+1,n):
            c=sp.cancel(A[r,j]/A[r,r]); assert val(c)>=0
            for i in range(m): A[i,j]=sp.cancel(A[i,j]-c*A[i,r])
            for i in range(n): V[i,j]=sp.cancel(V[i,j]-c*V[i,r])
        r+=1
    assert all(A[i,j]==0 for i in range(m) for j in range(n) if i!=j or i>=r)
    assert all(sp.cancel(z)==0 for z in M*V[:,r:])
    return r,V[:,r:].applyfunc(lambda z:sp.cancel(z).subs(h,0))


def in_image(A,b):
    return A.rank()==A.row_join(b).rank()


def truncated(M,L,idx,target):
    m,n=M.shape
    blocks=[M.applyfunc(lambda a:sp.expand(a).coeff(h,k)) for k in range(L)]
    A=sp.zeros(m*L+len(idx),n*L)
    for i in range(L):
        for j in range(i+1): A[i*m:(i+1)*m,j*n:(j+1)*n]=blocks[i-j]
    for i,j in enumerate(idx): A[m*L+i,j]=1
    b=sp.zeros(m*L+len(idx),1)
    for i,v in enumerate(target): b[m*L+i,0]=v
    return in_image(A,b)


def matrix_checks():
    rng=Random(172)
    matrices=[sp.Matrix([[h**5,0]]),sp.Matrix([[1,h],[h,h*h]]),sp.Matrix([[h**2,h],[0,h**3]])]
    for _ in range(10):
        m=rng.randrange(1,4); n=rng.randrange(2,5)
        matrices.append(sp.Matrix(m,n,lambda i,j:sum(rng.randrange(-1,2)*h**k for k in range(3))))
    count=0
    for M in matrices:
        m,n=M.shape
        r,B=local_kernel(M)
        assert r==M.rank()
        D=max([int(sp.Poly(z,h).degree()) for z in M if z!=0],default=0)
        L=r*D+1
        for idx in ([0],list(range(n))):
            for target in ([0]*len(idx),[1]+[0]*(len(idx)-1)):
                exact=in_image(B.extract(idx,list(range(B.cols))),sp.Matrix(target))
                assert truncated(M,L,idx,target)==exact
                count+=1
    assert truncated(matrices[0],5,[0],[1])
    assert not truncated(matrices[0],6,[0],[1])
    print(f"DVR jet lifting: {count} exact rank comparisons across {len(matrices)} polynomial matrices PASS")
    print("Sharp toy valuation 5: order 4 passes, order 5 fails PASS")


if __name__=='__main__':
    moment_checks(); matrix_checks()
    print("All finite checks passed. These checks are not a formal proof.")
