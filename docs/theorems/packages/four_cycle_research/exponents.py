#!/usr/bin/env python3
"""Independent finite strategy and exponent arithmetic checks."""
from itertools import product
from decimal import Decimal, getcontext
from fractions import Fraction as F
getcontext().prec=50
r=(Decimal(7)-Decimal(19).sqrt())/6
x=1-r/2; y=1-r
omega=x+y+y*y/(4*x)
print('tau =',r)
print('gamma =',1+r)
print('omega(1-tau/2, 1-tau, 1-tau) =',omega)
print('square-substitution exponent =',Decimal(16)/11)
print('improvement =',Decimal(16)/11-1-r)
assert abs(omega-1-r)<Decimal('1e-47')
# Rigorous rational bracket for the smaller root: f decreases on [0,1].
f=lambda t:6*t*t-14*t+5
lo=F(440183509409,10**12); hi=F(440183509410,10**12)
assert f(lo)>0>f(hi) and F(2,5)<lo<hi<F(1,2)
# Every pattern admits one of the three strategies, including reversals.
counts=[0,0,0]
for c in product(range(3),repeat=4):
    if any(c[i]==c[(i+1)%4]==0 for i in range(4)): counts[0]+=1
    elif any(c[i]!=2 and c[(i+2)%4]!=2 for i in range(2)): counts[1]+=1
    else:
        assert any(c[i]==c[(i+s)%4]==2 and c[(i+2*s)%4]!=0
                   for i in range(4) for s in (-1,1))
        counts[2]+=1
assert sum(counts)==81
print('Class patterns by chosen strategy (adjacent L, sparse, rectangular):',counts)
