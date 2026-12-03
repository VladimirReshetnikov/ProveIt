"""Rational interval certificate for the AF-F16 parameter choices.

All decisions (including strict inequalities) use exact Fractions. Decimal
strings are only for display. The logarithm series is bounded analytically.
"""
from fractions import Fraction as F
from decimal import Decimal, localcontext
from dataclasses import dataclass

@dataclass(frozen=True)
class I:
    lo: F
    hi: F
    def __add__(self, other):
        o=as_i(other); return I(self.lo+o.lo,self.hi+o.hi)
    __radd__=__add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self,other): return self + (-as_i(other))
    def __rsub__(self,other): return as_i(other) + (-self)
    def __mul__(self,other):
        o=as_i(other); a=[self.lo*o.lo,self.lo*o.hi,self.hi*o.lo,self.hi*o.hi]
        return I(min(a),max(a))
    __rmul__=__mul__
    def __truediv__(self,other):
        o=as_i(other); assert o.lo>0 or o.hi<0
        return self * I(1/o.hi,1/o.lo)

def as_i(x): return x if isinstance(x,I) else I(F(x),F(x))

def ln_near(x,n=32):
    # x in [1,2]; z=(x-1)/(x+1) is in [0,1/3].
    assert 1<=x<=2
    z=(x-1)/(x+1)
    s=2*sum((z**(2*j+1)/F(2*j+1) for j in range(n)),F(0))
    tail=2*z**(2*n+1)/(F(2*n+1)*(1-z*z))
    return I(s,s+tail)

def ln(x):
    x=F(x); assert x>0
    k=0
    while x>2: x/=2; k+=1
    while x<1: x*=2; k-=1
    return ln_near(x)+k*ln_near(F(2))

def H(x): return -x*ln(x)-(1-x)*ln(1-x)

def show(x):
    # Display rounded decimal estimates of already certified intervals.
    def f(v):
        with localcontext() as ctx:
            ctx.prec=30
            return str(Decimal(v.numerator)/Decimal(v.denominator))[:16]
    return f(x.lo)+' .. '+f(x.hi)

if __name__=='__main__':
    t=F(57,500)
    q=(H(t)+t*ln(9))/ln(4)
    assert q.hi<F(437,1000)
    print('q interval:', show(q))
    for c,b,g0 in [(F(12),10,F(16,1000)),(F(14),12,F(30,1000)),(F(107,5),18,F(67,1000))]:
        g=t*ln((c-1)/9)/ln(4)
        R=ln(4)/(c*ln(10)-c/2*H(1/c)-(c-1)*ln(3)+g*ln(4))
        assert g.lo>g0 and R.lo>F(1,b)
        # Strict margin absorbs the logarithmic factors of AF-F16.
        print(f'c={c}, padding D^{b}, gamma target={g0}: gamma {show(g)}; R {show(R)}; PASS')
    for r in (3,4,5):
        q0=F(437,1000)
        for g0 in (F(63,1000),F(67,1000)):
            print(f'r={r}, gamma={float(g0):.3f}, denominator={float(r*q0+g0):.6f}, '
                  f'matched-space explicit query={float(q0+g0/r):.6f}')
