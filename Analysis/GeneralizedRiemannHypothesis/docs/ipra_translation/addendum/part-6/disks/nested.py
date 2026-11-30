#!/usr/bin/env python3
"""A bounded refinement of the original Dirichlet monomial-disk predicate.

The Dirichlet branch is a mathematical reference implementation. The clocks
in it are deliberately large. The portable smoke test uses polynomial
functions and exercises the original rational-circle dominance calculation.
"""
import argparse
from fractions import Fraction as F
from pathlib import Path
import sys

REF = Path(__file__).resolve().parent/'reference'
sys.path.insert(0,str(REF))
import attachment_evaluator as ev
import disk_certificate as dc
from disk_descent import witness_for_code

BASE_RADIUS=F(1,16)

def ceil(x):
    return -((-x.numerator)//x.denominator)

def ell(x):
    """Smallest nonnegative i with 2^i >= x."""
    return max(0,(ceil(F(x))-1).bit_length()) if x>1 else 0

def remaining(d):
    der=dc.box_derivative_bound(d.modulus,d.center,d.radius)
    def sample(s):
        return ev.evaluate(d.modulus,d.character,s,d.cutoff,F(1,1<<d.precision_bits))
    ratio=dc.dominance_ratio(d.center,d.radius,d.coefficient,d.order,
                             d.panels_per_quadrant,der,sample)
    return F(0) if ratio is None else (1-ratio)*ev.linf(d.coefficient)

def environment(d):
    H=1+ceil(abs(d.center[1])+d.radius)
    S=H+8
    M=16*(d.modulus+1)*S*S
    D1=1+8*d.modulus*S+8*d.modulus*S*S
    D=max(D1,dc.box_derivative_bound(d.modulus,d.center,d.radius))
    tau=min(F(1,4),d.center[0]-d.radius-F(1,2))
    J=8*ell(64*(M+1))
    e=4+ell(J+1)+6*J
    b=6+ell(J+1)
    C=max(4,ell(2*BASE_RADIUS/tau),e+ell(M)+6,ell(4*D)+3)
    return (S,M,D1,D,J,e,b,C)

def step(parent,k,s,env):
    S,M,D1,D,J,e,b,C=env
    u=s+k+C
    v=e+J*(u+2*J*b)
    lam=F(1,1<<v)
    eps=min(F(1,32),lam/32,F(1,1<<(s+2)),F(1,1<<(k+2)))
    answer=witness_for_code(parent,eps,REF)
    if answer is None:
        return 0
    z=answer[0]
    old=dc.decode(parent)
    q=old.modulus
    den=1<<(v+8)
    cap=q*(1+ceil(1024*q*S*S/lam))**2
    panels=1+ceil(64*(BASE_RADIUS*D1+2*J*(M+1))/lam)
    span=(M+1)*den
    for i in range(1,2*J,2):
        r=BASE_RADIUS/F(1<<(u+b*i))
        # Squaring is safe since the two radii are checked first.
        dist2=sum((z[j]-old.center[j])**2 for j in range(2))
        if r>=old.radius or dist2>=(old.radius-r)**2:
            continue
        for order in range(1,J+1):
            for a in range(-span,span+1):
                for c in range(-span,span+1):
                    if a==c==0:
                        continue
                    new=dc.Disk(q,old.character,z,r,(F(a,den),F(c,den)),
                                order,panels,cap,v+8)
                    if remaining(new)>=lam/8:
                        return dc.encode(new)
    return 0

def refine(code,depth):
    if depth<0 or not dc.bad_disk(code):
        return 0
    original=dc.decode(code)
    env=environment(original)
    S,M,D1,D,J,e,b,C=env
    s=ell(1/remaining(original))
    for k in range(depth):
        code=step(code,k,s,env)
        if not code:
            return 0
        s=e+J*(s+k+C+2*J*b)+3
    return code

def smoke():
    assert refine(0,5)==0
    assert [ell(F(3,2)),ell(1),ell(2),ell(4),ell(5)]==[1,0,1,2,3]
    # Displaced rational zero on an irrational-direction circle, multiple orders.
    z=(F(2,7),F(-1,11))
    for order in [1,2,3]:
        prev=None
        for k in range(5):
            r=F(1,1<<k)
            c=(z[0]+r/64,z[1]-r/64)
            def sample(s):
                return dc.pair_power(ev.sub(s,z),order),F(0)
            der=order*(r*F(33,32))**(order-1)
            coeff=(r**order,F(0))
            ratio=dc.dominance_ratio(c,r,coeff,order,96,der,sample)
            assert ratio is not None and (1-ratio)*coeff[0]>=coeff[0]/2
            if prev:
                center,radius=prev
                assert sum((c[i]-center[i])**2 for i in (0,1))<(radius-r)**2
            prev=c,r
    print('Original decoder rejection passed. 15 exact polynomial dominance and nesting checks passed.')
    # The precision exponents can be tested without constructing Taylor sums.
    for J,e,b,C,s0 in [(53,330,12,392,3),(172,1050,14,1200,1800)]:
        B=8*(J+1)*(s0+e+J*(C+2*J*b)+10)
        s=s0
        for k in range(32):
            assert s+k+1<=B**(k+1)
            s=e+J*(s+k+C+2*J*b)+3
    print('64 integer schedule checks passed. No accepted Dirichlet input is used.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--code',type=int)
    parser.add_argument('--depth',type=int,default=1)
    args=parser.parse_args()
    if args.code is None: smoke()
    else: print(refine(args.code,args.depth))
