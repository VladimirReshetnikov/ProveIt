"""Recompute the exponent balance (standard library only)."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
getcontext().prec = 50
r = D(6) - 2*D(7).sqrt()
pre = 4 - 2*r + r*r/4
query_batch = 2 + r
assert abs(pre-query_batch) < D('1e-45')
print('Independent ranges:')
print('  r =',r)
print('  time exponent =',query_batch)
print('  space exponent =',4-2*r)
print('  improvement over square tiling =',D(11)/4-query_batch)
r = F(5,8)
assert F(13,4)-r == 2+r == F(21,8)
print('Shared thresholds:')
print('  r =',r)
print('  time exponent =',2+r)
print('  space exponent =',3-r)
