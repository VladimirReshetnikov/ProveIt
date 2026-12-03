#!/usr/bin/env python3
"""Exact symbolic checks of the explicit examples, not of the general proof."""
from itertools import combinations
import sympy as s

T, U, X, Y, z = s.symbols('T U X Y z')
u, v, a, b = s.symbols('u v a b')
P = lambda t: (1-11*t)*z*z+6*t*z
Q = lambda t: 1+t*(z*z-6*z)
f = lambda n: ((1-11*T)*n*n+6*T*n)/(1+T*(n*n-6*n))

# Homogeneous chart identity and the diagonal factorization map.
binary = lambda x, y: s.Matrix([x*x+y*y,y*y-x*x,2*x*y])
J = s.diag(-1, 1, 1)
assert s.expand((binary(u,v).T*J*binary(a,b))[0]+2*(u*b-v*a)**2)==0
print('Circle chart: b(X)^T J b(Y) = -2 Delta(X,Y)^2.')

monomials=[u**i*v**(2-i)*a**j*b**(2-j) for i in range(3) for j in range(3)]
# For each total exponent the diagonal kernel has the expected adjacent-difference basis.
num=0
for total in range(5):
    group=[(i,total-i) for i in range(3) if 0<=total-i<=2]
    for (i,j),(k,l) in zip(group,group[1:]):
        diff=u**i*v**(2-i)*a**j*b**(2-j)-u**k*v**(2-k)*a**l*b**(2-l)
        q,r=s.div(diff,u*b-v*a,u,v,a,b)
        assert r==0
        assert all(ie[0]+ie[1]==1 and ie[2]+ie[3]==1 for ie,_ in s.Poly(q,u,v,a,b).terms())
        num+=1
assert num==4
print('Diagonal restriction: four adjacent-difference generators, all divisible by Delta.')

# Biquadratic resultant: the generic affine patch represents the homogeneous resultant.
R=s.resultant(P(T)-X*Q(T),P(U)-Y*Q(U),z)
res=s.factor(s.resultant(P(T),Q(T),z))
assert res.subs(T,0)==1
assert s.degree(R,X)==s.degree(R,Y)==2
assert s.expand(R.subs(U,T)-res*(X-Y)**2)==0
print('Resultant degrees: (2,2); diagonal factor:',res)
for n in range(12):
    # Substitute homogeneous coordinates (numerators and denominators) in the form.
    val=s.Poly(R,X,Y)
    check=sum(co*P(T).subs(z,n)**i*Q(T).subs(z,n)**(2-i)*P(U).subs(z,n)**j*Q(U).subs(z,n)**(2-j) for (i,j),co in val.terms())
    assert s.expand(check)==0
print('Resultant vanishing: exact checks for the first twelve seeds.')

F = P(T)/Q(T)
assert s.cancel(F-z*z+T*z*(z-1)*(z-2)*(z-3)/Q(T))==0
for n in range(4): assert s.cancel(f(n)-n*n)==0
for n in range(4,15): assert s.diff(f(n),T).subs(T,0)==-n*(n-1)*(n-2)*(n-3)
print('Fixed-anchor identity: exactly four integer seeds give constant functions.')

# All quartets checked in the proof by Rolle; finite sample checked via exact rational arithmetic.
y=s.symbols('y',positive=True)
w=-y*y-11*y+6*y**s.Rational(3,2)+6*y**s.Rational(1,2)
assert s.simplify(s.diff(w,y,3)-9*(1-y)/(4*y**s.Rational(5,2)))==0
cr=(f(4)-f(6))*(f(5)-f(7))/((f(4)-f(7))*(f(5)-f(6)))
expected=32*(175*T*T-28*T+1)*(720*T*T-124*T+5)/((1680*T*T-283*T+11)*(1800*T*T-295*T+11))
assert s.cancel(cr-expected)==0
assert s.diff(cr,T).subs(T,0)==-s.Rational(448,1331)
count=0
for ns in combinations(range(4,14),4):
    rows=[[1,n*n,n**4,-n*(n-1)*(n-2)*(n-3)] for n in ns]
    assert s.det(s.Matrix(rows))!=0
    count+=1
print('Cross-ratio example derivative: -448/1331; exact nonzero velocity determinants:',count)

# Eight tensor rows for a five-anchor and three-translate example, at a rational specialization
# of the two independent copies of the transcendental translation parameter.
points=[(i,i) for i in range(5)]+[(10+i,20+i) for i in range(3)]
M=s.Matrix([[l**i*r**j for i in range(3) for j in range(3)] for l,r in points])
assert M.rank()==8
print('Circle row rank example: 8 (nonzero rational minor).')
print('All exact checks passed; general results are proved in paper.tex.')
