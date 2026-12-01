#!/usr/bin/env python3
"""Exact finite diagnostics of rational-center Cayley localization.

Imports only the independent integer-scaled Ryser implementation and elementary
matrix helpers in verify_spectral_lift.py. No numerical linear algebra is used.
These finite checks do not replace the proof for arbitrary dimension.
"""
from fractions import Fraction as F
from math import prod
from pathlib import Path
import json

from verify_spectral_lift import (permanent_ryser, transpose, matmul, eye,
                                 rotation, fixed_spectrum)


def add(a,b):
    return [[x+y for x,y in zip(ar,br)] for ar,br in zip(a,b)]


def scale(a,t):
    return [[t*x for x in row] for row in a]


def determinant(a):
    b = [row[:] for row in a]
    ans = F(1)
    for j in range(len(b)):
        pivot = next((i for i in range(j,len(b)) if b[i][j]),None)
        if pivot is None:
            return F(0)
        if pivot != j:
            b[j],b[pivot] = b[pivot],b[j]
            ans = -ans
        x = b[j][j]
        ans *= x
        for i in range(j+1,len(b)):
            z = b[i][j]/x
            for k in range(j+1,len(b)):
                b[i][k] -= z*b[j][k]
            b[i][j] = F(0)
    return ans


def inverse(a):
    n = len(a)
    b = [row[:] + unit for row,unit in zip(a,eye(n))]
    for j in range(n):
        pivot = next((i for i in range(j,n) if b[i][j]),None)
        if pivot is None:
            raise ValueError('Singular matrix')
        b[j],b[pivot] = b[pivot],b[j]
        x=b[j][j]
        b[j]=[z/x for z in b[j]]
        for i in range(n):
            if i != j:
                z = b[i][j]
                b[i] = [u-z*v for u,v in zip(b[i],b[j])]
    return [row[n:] for row in b]


def signed_rows(a, signs):
    return [[s*x for x in row] for s,row in zip(signs,a)]


def greedy_signs(c,b):
    """At stage j, unfinished diagonal entries remain zero."""
    x = [F(0)]*len(c)
    trace = []
    for j in range(len(c)):
        before = determinant(add(c,signed_rows(b,x)))
        assert before != 0
        x[j] = F(1)
        plus = determinant(add(c,signed_rows(b,x)))
        x[j] = F(-1)
        minus = determinant(add(c,signed_rows(b,x)))
        assert plus+minus == 2*before
        assert plus != 0 or minus != 0
        x[j] = F(1 if plus else -1)
        assert determinant(add(c,signed_rows(b,x))) != 0
        trace.append({'step':j,'before':str(before),'plus':str(plus),
                      'minus':str(minus),'selected':int(x[j])})
    return x,trace


def lagrange_at(xs,ys,target):
    return sum((y*prod((target-z)/(x-z) for j,z in enumerate(xs) if j != i)
                for i,(x,y) in enumerate(zip(xs,ys))),F(0))


def cayley(c,k,t):
    e=eye(len(c))
    denominator_matrix=add(e,scale(k,-t))
    q=determinant(denominator_matrix)
    assert q > 0
    out=matmul(c,matmul(add(e,scale(k,t)),inverse(denominator_matrix)))
    return out,q


def orthogonal(d, shift):
    out=eye(d)
    for i in range(d-1):
        c,s=rotation(F(i+shift+1,i+shift+4))
        g=eye(d)
        g[i][i]=g[i+1][i+1]=c
        g[i][i+1]=s
        g[i+1][i]=-s
        out=matmul(g,out)
    return out


def run():
    cases=[]
    for d in (1,2,3):
        center=orthogonal(d,0)
        other=orthogonal(d,2)
        reflected=signed_rows(other,[-1]+[1]*(d-1))
        scenarios=[('negative_identity',eye(d),scale(eye(d),F(-1))),
                   ('negative_center',center,scale(center,F(-1))),
                   ('generic_rotations',center,other),
                   ('opposite_components',center,reflected)]
        for name,c,b in scenarios:
            assert matmul(transpose(c),c)==eye(d)
            assert matmul(transpose(b),b)==eye(d)
            initial_singular=determinant(add(c,b))==0
            signs,trace=greedy_signs(c,b)
            db=signed_rows(b,signs)
            rmat=matmul(transpose(c),db)
            assert determinant(add(rmat,eye(d))) != 0
            k=matmul(add(rmat,scale(eye(d),F(-1))),inverse(add(rmat,eye(d))))
            assert transpose(k)==scale(k,F(-1))
            endpoint,q1=cayley(c,k,F(1))
            assert endpoint==db
            assert cayley(c,k,F(0))[0]==c
            assert matmul(transpose(endpoint),endpoint)==eye(d)
            norm1=sum(abs(x) for row in k for x in row)
            degree_bound=2*d*d
            for radius in (F(1,1000),F(3,2)):
                delta=min(radius,F(1))/(8*degree_bound*(1+norm1))
                xs=[j*delta for j in range(degree_bound+1)]
                assert len(set(xs))==degree_bound+1
                localized=[]
                denominator=[]
                maximum_distance_squared=F(0)
                for t in xs:
                    matrix,qt=cayley(c,k,t)
                    assert matmul(transpose(matrix),matrix)==eye(d)
                    distance2=sum((matrix[i][j]-c[i][j])**2
                                  for i in range(d) for j in range(d))
                    assert distance2 < radius*radius/16
                    assert distance2 <= 4*t*t*sum(x*x for row in k for x in row)
                    maximum_distance_squared=max(maximum_distance_squared,distance2)
                    localized.append(matrix)
                    denominator.append(qt)
                for alpha in (F(1,2),F(1),F(1,1000)):
                    def polynomial_value(t):
                        matrix,qt=cayley(c,k,t)
                        return qt**(2*d)*permanent_ryser(fixed_spectrum(matrix,alpha))
                    vals=[qt**(2*d)*permanent_ryser(fixed_spectrum(matrix,alpha))
                          for matrix,qt in zip(localized,denominator)]
                    restored=lagrange_at(xs,vals,F(1))/q1**(2*d)
                    target=permanent_ryser(fixed_spectrum(b,alpha))
                    assert permanent_ryser(fixed_spectrum(db,alpha))==target
                    assert restored==target
                    # An extra extrapolation beyond the recovered endpoint.
                    assert lagrange_at(xs,vals,F(2))==polynomial_value(F(2))
                    cases.append({'dimension':d,'scenario':name,
                                  'initial_C_plus_B_singular':initial_singular,
                                  'signs':[int(x) for x in signs],
                                  'K_zero':norm1==0,'alpha':str(alpha),
                                  'radius':str(radius),'sample_count':degree_bound+1,
                                  'degree_bound':degree_bound,'delta':str(delta),
                                  'distance_squared_bound_verified':'distance^2 < radius^2/16',
                                  'target':str(target),'recovered':str(restored),
                                  'greedy_trace':trace,'passed':True})
    report={'status':'PASS','scope':'Finite exact rational diagnostics, not a formal proof.',
            'arithmetic':'fractions.Fraction throughout; independent integer-scaled Ryser permanent',
            'checks':['greedy sign selection with unfinished coordinates zero',
                      'affine determinant identity at every greedy step',
                      'nonzero denominators and exact inverses',
                      'skew symmetry of K',
                      'Cayley endpoints C and D B',
                      'exact orthogonality at every sample',
                      'strict Frobenius localization inside radius/4',
                      'row-sign invariance of P_alpha',
                      'degree-bound interpolation at t=1 and extra extrapolation at t=2'],
            'case_count':len(cases),'cases':cases}
    output=Path(__file__).resolve().parents[1]/'checks'/'localization_verification.json'
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':'PASS','case_count':len(cases),'output':str(output)},indent=2))

if __name__=='__main__':
    run()
