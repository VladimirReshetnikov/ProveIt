"""Exact rational checks for the principal exponent calculation."""
from fractions import Fraction as F
r,s=F(1613,2000),F(5031,10000)
major=1+1/(4*r)
minor=1+r-s+max(0,(1+r)*s-r)**2/(4*r*s)
query=r+s
space=2-r
assert major<F('1.309982')
assert minor<F('1.309855')
assert query==F('1.3096') and space==F('1.1935')
assert 2*s<=max(major,minor,query)
for k,v in [('r',r),('s',s),('major',major),('minor',minor),('query',query),('space',space)]:
    print(k,v,format(float(v),'.12f'))
