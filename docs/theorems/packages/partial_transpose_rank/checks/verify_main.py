#!/usr/bin/env python3
"""Exact finite and symbolic checks, not a proof of the asymptotic input theorems.

Uses only the Python standard library. Run from any directory.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json

def eye(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def add(*ms): return [[sum(m[i][j] for m in ms) for j in range(len(ms[0]))] for i in range(len(ms[0]))]
def neg(m): return [[-x for x in row] for row in m]
def scale(m,q): return [[x*q for x in row] for row in m]
def kron(a,b):
    return [[a[i][j]*b[k][l] for j in range(len(a)) for l in range(len(b))]
            for i in range(len(a)) for k in range(len(b))]
def rank(m,p=None):
    a=[[Q(x) if p is None else int(x)%p for x in row] for row in m]
    n=len(a); r=0
    for c in range(n):
        pivot=next((i for i in range(r,n) if a[i][c]),None)
        if pivot is None: continue
        a[r],a[pivot]=a[pivot],a[r]
        z=a[r][c]; inv=1/z if p is None else pow(z,-1,p)
        a[r]=[x*inv if p is None else x*inv%p for x in a[r]]
        for i in range(n):
            if i!=r and a[i][c]:
                z=a[i][c]
                a[i]=[x-z*y if p is None else (x-z*y)%p for x,y in zip(a[i],a[r])]
        r+=1
        if r==n: break
    return r
def pt(m,dims,mask):
    labels=list(product(*[range(d) for d in dims]));index={x:i for i,x in enumerate(labels)}
    out=[]
    for x in labels:
        row=[]
        for y in labels:
            xx=list(x);yy=list(y)
            for k in mask: xx[k],yy[k]=yy[k],xx[k]
            row.append(m[index[tuple(xx)]][index[tuple(yy)]])
        out.append(row)
    return out
def mass(m): return sum(abs(x) for row in m for x in row)
def negative_mass(m): return sum(max(Q(0),-x) for row in m for x in row)

checks={}
# Ellipse construction: check all algebraic identities in squared rates exactly.
for k in range(1,126):
    a2=Q(9*k,126); b2=4-a2/3; u2=5-b2; v2=b2-1
    assert a2>0 and a2<9 and b2>1 and b2<4 and u2>0 and v2>0
    assert u2+v2==4 and a2+b2==2*(u2+1) and v2+1==b2
checks['ellipse_fusion_rational_parameter_checks']=125

# Weighted three-type formula parameterized rationally by h and v.
for h,v in product([Q(i,5) for i in range(1,11)],repeat=2):
    u2=(h*h+v*h)/2; R=h+v
    assert -u2+h*h/2 == -v*h/2
    assert R*R == 2*u2+v*v+v*h == 4*u2-h*h+v*v
    assert 0<h*h<4*u2
checks['weighted_three_type_rational_parameter_checks']=100

# Equicorrelation matrix and its four transversal sign norms.
signs=[(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]
for k in range(1,60):
    rho=Q(-1,2)+Q(3*k,120)
    assert 1-rho>0 and 1+2*rho>0
    G=[[Q(1) if i==j else rho for j in range(3)] for i in range(3)]
    norms=[sum(Q(s[i])*G[i][j]*s[j] for i in range(3) for j in range(3)) for s in signs]
    assert norms[0]==3+6*rho
    assert norms[1:]==[3-2*rho]*3
checks['equicorrelation_sign_norm_checks']=59

# Integral two-factor and three-factor identities, including characteristic two.
swap=[[Q(0) for _ in range(4)] for _ in range(4)]
for i,j in product(range(2),repeat=2):swap[2*i+j][2*j+i]=1
A=add(eye(4),neg(swap)); B=pt(swap,(2,2),(1,))
assert add(A,pt(B,(2,2),(1,)))==eye(4)
P0=[[Q(1),Q(0)],[Q(0),Q(0)]];P1=[[Q(0),Q(0)],[Q(0),Q(1)]]
A1=kron(B,P1);A2=kron(B,P0);A3=kron(A,eye(2))
pieces=[pt(A1,(2,2,2),(0,)),pt(A2,(2,2,2),(1,)),pt(A3,(2,2,2),(2,))]
assert add(*pieces)==eye(8)
fields={}
for p in [None,2,3,5,7,11]:
    rr=[rank(z,p) for z in (A1,A2,A3)]
    assert rr==[1,1,2]
    fields['Q' if p is None else 'F_'+str(p)]=rr
checks['integral_three_type_identity_ranks']=fields
normalized=[scale(z,Q(1,8)) for z in pieces]
kappa=sum(mass(z) for z in normalized);eta=sum(negative_mass(z) for z in normalized)
assert kappa==2 and eta==Q(1,2) and 4*kappa==8
checks['three_type_cancellation_equality']={'D':8,'rank_sum':4,'kappa':str(kappa),'eta':str(eta)}

result={'status':'all_checks_passed','scope':'Finite exact identities and algebraic consistency. These checks do not prove the repository inputs or certify historical novelty.',
        'checks':checks}
out=Path(__file__).with_name('main_checks.json');out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
