"""Exact arithmetic for the concrete trade-off exponents."""
from fractions import Fraction as F

gamma=F(63,1000);q=F(437,1000);t=F(1,2)
saving=(3+gamma)*t-1
explicit=3*t-1
same_space=(1+saving)/3
assert q<t
assert saving==F(1063,2000)
assert same_space==F(1021,2000)
assert saving-explicit==F(63,2000)
for name,x in [('query exponent',t),('space denominator exponent',saving),('explicit-table denominator exponent',explicit),('space saving at matched query',saving-explicit),('explicit equal-space query exponent',same_space),('query exponent saving at equal space',same_space-t),('sparse-tree crossover',1/(2+gamma)),('space denominator at t=2/3',(3+gamma)*F(2,3)-1)]:
    print(f'{name:43s} {x!s:>12s} = {float(x):.8f}')
