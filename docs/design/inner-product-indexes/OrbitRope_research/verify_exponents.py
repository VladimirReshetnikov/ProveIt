"""Rational interval proof of the numerical AF-F16 instantiation.
All comparisons are exact Fraction arithmetic; decimals printed for orientation.
"""
from fractions import Fraction as F

# Positive logs via atanh; range-reduce to [1,2]. For z in [0,1/3],
# 2*sum_{k=0}^{K-1} z^(2k+1)/(2k+1) <= log x <= sum + tail.
def small_log(x,K=40):
    assert 1<=x<=2
    z=(x-1)/(x+1);zz=z*z;t=z;s=F(0)
    for k in range(K):s+=2*t/(2*k+1);t*=zz
    return s,s+2*t/((2*K+1)*(1-zz))

def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,c):return (a[0]*c,a[1]*c) if c>=0 else (a[1]*c,a[0]*c)
def div(a,b):
    assert b[0]>0
    xs=[x/y for x in a for y in b];return min(xs),max(xs)
def log(x):
    x=F(x);assert x>0;k=0
    while x>2:x/=2;k+=1
    while x<1:x*=2;k-=1
    return add(small_log(x),mul(small_log(F(2)),k))
def H(t):return add(mul(log(t),-t),mul(log(1-t),-(1-t)))

c=F(107,5);t=F(113,1000);L=log(4)
g=div(mul(log((c-1)/9),t),L)
q=div(add(H(t),mul(log(9),t)),L)
# Denominator of R_c(g): gamma log 4 = theta log((c-1)/9).
den=add(sub(sub(mul(log(10),c),mul(H(1/c),c/2)),mul(log(3),c-1)),mul(log((c-1)/9),t))
R=div(L,den)
assert F(667,10000)<g[0] and g[1]<F(668,10000)
assert F(4335,10000)<q[0] and q[1]<F(4336,10000)
assert R[0]>F(1,18)
assert g[0]+F(434,1000)>F(1,2)
assert 1-g[0]<F(934,1000)
for name,a in [('gamma',g),('q',q),('R',R),('gamma+q',add(g,q))]:
    print(f'{name}: {float(a[0]):.15f} .. {float(a[1]):.15f}; exact interval width < {float(a[1]-a[0]):.3g}')
print('All exact rational exponent inequalities passed.')
