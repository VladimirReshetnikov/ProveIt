"""Exact parameter arithmetic for the conditional update exponent."""
from fractions import Fraction as F
from math import sqrt
w=F(9,4); e=e1=F(1,51); e2=F(5,51); delta=F(3,51)
t=F(2,3)-e
omega=lambda x,y: x+(w-1)*y
budget=F(4,3)-2*e1
r1=omega(F(2,3)-e1,F(1,3)+e1)
r2=omega(F(2,3)+2*e,F(1,3)-e1+e2)
assert (5-2*w)/(6*w+12)==e
assert t==F(11,17)
assert w*(F(2,3)+2*e)==1-delta+t
assert r1<=budget and r2<=budget
assert e1>=e and 3*e1+2*e<=e2 and 3*e<=delta
assert e1<=F(1,6) and e<=F(1,15) and e1-e2<=F(1,3)
assert F(2,3)+2*e<=1-3*e and F(2,3)-4*e<=1-3*e
for key,val in [('square exponent',w),('update exponent',t),('warm-up #1',r1),('warm-up #2',r2),('warm-up budget',budget),('phase length',1-delta),('phase work',1-delta+t)]:
    print(f'{key:22s} {str(val):>7s} = {float(val):.12f}')
gamma=(13-sqrt(19))/6
print(f'static exponent = {gamma:.12f}')
print(f'trial/static crossover exponent = {gamma-float(t):.12f}')
print('All stated parameter checks passed.')
