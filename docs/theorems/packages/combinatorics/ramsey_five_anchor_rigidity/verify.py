#!/usr/bin/env python3
"""Exact symbolic checks for the five-anchor paper. Requires SymPy.
These computations are sanity checks, not a formal verification of the theorem.
"""
from itertools import combinations, permutations
import sympy as s

T,V,X,Y,z,t=s.symbols('T V X Y z t')
h=V-T

def det(rows):
    n=len(rows)
    return s.expand(sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))*s.prod(rows[i][p[i]] for i in range(n)) for p in permutations(range(n))))

def cross_ratio(vals):
    a,b,c,d=vals
    return s.cancel((a-c)*(b-d)/((a-d)*(b-c)))

# Verify the circle-form normalization and the sharpness pencil.
b=lambda x:s.Matrix([1+x*x,1-x*x,2*x])
assert s.expand((b(X).T*s.diag(-1,1,1)*b(Y))[0]+2*(X-Y)**2)==0
P=s.prod(z-j for j in range(1,5)); D=z*z-10*z+35; B=50*z-24
assert s.expand(z*z*D-B-P)==0
f=lambda zz:s.cancel((zz*zz+t*B.subs(z,zz))/(1+t*D.subs(z,zz)))
assert all(f(j)==j*j for j in range(1,5))
assert s.cancel(s.diff(f(z),t).subs(t,0)+P)==0
print('Circle normalization and four-anchor quadratic pencil: PASS')

# Pick moving positive integer labels, with all cross-ratio derivatives nonzero.
# The determinant of [1, u, u^2, velocity] tests the interpolation criterion.
def velocity_row(j):
    return [1,j*j,j**4,-int(P.subs(z,j))]
labels=list(range(1,5)); candidate=5
while len(labels)<16:
    if all(det([velocity_row(j) for j in (*triple,candidate)])!=0 for triple in combinations(labels,3)):
        labels.append(candidate)
    candidate+=1
assert all(det([velocity_row(j) for j in q])!=0 for q in combinations(labels,4) if max(q)>4)
print('Four-anchor example labels:',labels)
print('All',s.binomial(len(labels),4)-1,'mixed-quartet velocity determinants: PASS')

# Independent determinant and Cramer/adjugate polynomial certificates.
u=[5,6,7,8]; slopes=[1,1,1,2]
x=[a+b*T for a,b in zip(u,slopes)]; y=[a+b*V for a,b in zip(u,slopes)]
expected=[1296,1512,1808,2232,2880]
for omitted in range(5):
    retained=[j for j in range(5) if j!=omitted]
    Q=s.prod(X-j for j in retained[:2])*s.prod(Y-j for j in retained[2:])
    assert all(Q.subs({X:j,Y:j})==0 for j in retained)
    M=[[-b,-b*(xx+yy)/2,-b*xx*yy,s.expand(Q.subs({X:xx,Y:yy}))] for b,xx,yy in zip(slopes,x,y)]
    rhs=[-b*b for b in slopes]
    delta=det(M)
    assert delta.subs({T:0,V:0})==expected[omitted]
    w=[]
    for j in range(4):
        w.append(det([[rhs[i] if k==j else M[i][k] for k in range(4)] for i in range(4)]))
    H=s.expand(delta*(X-Y)**2+h*(X-Y)*(w[0]+w[1]*(X+Y)/2+w[2]*X*Y)+h*h*w[3]*Q)
    assert all(s.expand(H.subs({X:j,Y:j}))==0 for j in retained)
    for i in range(4):
        assert s.expand(H.subs({X:x[i],Y:y[i]},simultaneous=True))==0
    assert s.expand(H.subs(V,T)-delta.subs(V,T)*(X-Y)**2)==0
    print(f'Anchor deletion {omitted}: det(0,0)={expected[omitted]}; all identities PASS')
assert s.cancel(cross_ratio([5+t,6+t,7+t,8+2*t])-2*(t+2)/(t+3))==0
print('Nonconstant moving cross-ratio: PASS')
print('All exact checks passed.')
