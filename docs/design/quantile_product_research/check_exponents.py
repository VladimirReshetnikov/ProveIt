#!/usr/bin/env python3
"""Exact rational check of the exponent choices in the proof."""
from fractions import Fraction as F
D=F(1,18); theta=F(479,1000); d=D*theta
q=F(437,1000); gamma=F(63,1000)
delta=F(7,3000)
prep=[3-gamma*D,2+D,3+2*d-D,2+d]
query=1-d+q*D
assert max(prep)==3-delta
assert query==1-delta
assert d==F(479,18000)
assert 2+d<=3-d
assert q*D<d
assert theta==(1+q)/3
print('Preprocessing exponents:', ', '.join(f'{x} = {float(x):.10f}' for x in prep))
print('Query exponent:', query, '=', float(query))
print('Common saving:', delta, '=', float(delta))
print('Long-data exponent, n^2 queries:',3-d,'=',float(3-d))
for t in [F(4685,10000),theta,F(49,100)]:
    p=3-min(gamma,1-2*t)*D
    a=1-(t-q)*D
    print('theta',t,'prep',p,float(p),'query',a,float(a))
print('PASS: exact rational inequalities')
