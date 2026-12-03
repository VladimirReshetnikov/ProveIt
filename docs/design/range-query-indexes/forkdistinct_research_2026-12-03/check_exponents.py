"""Exact rational enclosures and identities for the stated exponents."""
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec=45

def beta(a):
    h=1-a
    return h/2+h*h/(8*a)

def P(a): return 1+beta(a)

def poly(a): return 19*a*a-10*a-1

a0,a1=F(612276293721,10**12),F(612276293722,10**12)
assert poly(a0)<0<poly(a1)
assert F(1,2)<a0<a1<F(13,21)<F(2,3)
assert 2*a0<P(a0) and 2*a1>P(a1)
assert P(F(1,2))==F(21,16)
assert 1+F(5,8)*(1-F(13,21))==2*F(13,21)
assert 2-F(2,3)==2*F(2,3)
# Dense unblocked optimum: beta=(5-sqrt(7))/8,
# equivalent to 32 beta^2 -40 beta +9=0.
b0,b1=F(294281086116,10**12),F(294281086117,10**12)
f=lambda b:32*b*b-40*b+9
assert f(b0)>0>f(b1)
assert F(1,4)<b0<b1<F(5,16)
for a in (F(1,2),F(3,5),a0,a1,F(2,3),F(9,10)):
    h=1-a;b=beta(a)
    assert 0<b<h and a>=h/2 and h+a==1 and 2*h<=1
    assert 1+h-b+h*h/(4*a)==1+b
eta=(Decimal(5)+2*Decimal(11).sqrt())/19
b=(Decimal(5)-Decimal(7).sqrt())/8
print('Streaming balanced build exponent:', F(21,16))
print('Dense balanced build exponent:', 1+b)
print('Dense peak-space exponent:', Decimal('1.5')-b)
print('Real-time rectangular exponent:', eta)
print('Real-time square exponent:', F(13,21))
print('Real-time elementary exponent:', F(2,3))
print('Exact rational enclosures and balance identities verified.')
