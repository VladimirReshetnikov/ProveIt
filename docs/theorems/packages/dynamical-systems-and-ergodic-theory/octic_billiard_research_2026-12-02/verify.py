#!/usr/bin/env python3
"""Exact finite regression checks for the octic billiard construction."""
import json
from pathlib import Path
from fractions import Fraction as F
import sympy as sp
from compiler import compile_instance, poly_eval, H_eval, H_gradient, dot, norm2

HERE=Path(__file__).resolve().parent

def neg(x): return tuple(-a for a in x)
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def mul(a,x): return tuple(a*v for v in x)
def T(x):
    return tuple(y for a,b in zip(x[::2],x[1::2]) for y in (a+b,a-b))

def check_square(c,points):
    assert len(set(points))==4
    for j,x in enumerate(points):
        prev, nxt=points[(j-1)%4],points[(j+1)%4]
        assert norm2(x)==1 and H_eval(c,x)==0
        g=H_gradient(c,x)
        assert g==mul(16*c['M']**2,x)
        incoming=sub(x,prev); outgoing=sub(nxt,x)
        assert norm2(incoming)==norm2(outgoing)==2
        factor=F(2*dot(incoming,g),norm2(g))
        assert outgoing==sub(incoming,mul(factor,g))
    p=[T(x) for x in points]
    velocities=[mul(F(1,2),sub(p[(i+1)%4],p[i])) for i in range(4)]
    for j,x in enumerate(p):
        assert norm2(x)==2 and norm2(velocities[j])==1
        assert all(isinstance(v,(int,F)) for v in x+velocities[j])
        # Gradient of H'(p)=256H(Tp/2) is 128T grad H(Tp/2).
        g=mul(128,T(H_gradient(c,points[j])))
        vin=velocities[(j-1)%4]
        assert velocities[j]==sub(vin,mul(F(2*dot(vin,g),norm2(g)),g))
    return {'impacts_unit_sphere':[[str(v) for v in x] for x in points],
            'scaled_impacts':[[str(v) for v in x] for x in p],
            'scaled_unit_velocities':[[str(v) for v in x] for x in velocities],
            'flight_times':[2]*4,'length':8}

def local_b(p,k):
    if p==2:
        a=1
        for j in range(3,max(k,3)):
            if (a*a+7)%(2**(j+1)):
                a+=2**(j-1)
            assert (a*a+7)%(2**(j+1))==0
        return (a,2,1,1)
    a,b=next((a,b) for a in range(1,p) for b in range(p) if (a*a+b*b+1)%p==0)
    for j in range(1,k):
        a=next(a+h*p**j for h in range(p) if ((a+h*p**j)**2+b*b+1)%p**(j+1)==0)
    return (a,b,0,0)


def main():
    R,P,M=sp.symbols('R P M',nonzero=True)
    u=(R-1)/(R+1); v=P/(M*(R+1)**2)
    assert sp.cancel(u**3+u-v*v-(2*M*M*(R**4-1)-P*P)/(M*M*(R+1)**4))==0
    # The binary specialization has no repeated roots for these exact scales.
    records=[]
    square=None
    for name in ['soluble','insoluble']:
        data=json.loads((HERE/f'{name}.json').read_text())
        c=compile_instance(data)
        (HERE/f'{name}_compiled.json').write_text(json.dumps(c,indent=2)+'\n')
        d=c['dimension']; n=c['padded_n']; m=c['M']; C=c['C']; delta=F(c['delta']); eps=F(c['epsilon'])
        assert F(89)*delta<=eps and 10*delta<=eps and 7*delta<1
        assert delta==F(d*C*C,2*m*m)
        N=tuple([F(1)]+[F(0)]*(d-1))
        for x in [N,neg(N)]:
            assert H_eval(c,x)==0 and H_gradient(c,x)==mul(16*m*m,x)
        z=sp.symbols('z')
        assert poly_eval(c['P_terms'],(z,1)+(0,)*(d-2)).expand()==1250+z*z
        L=sp.Poly(2*m*m*(1+z*z)**4-(1250+z*z)**2,z)
        assert sp.gcd(L,L.diff()).degree()==0
        # Check local W certificates at 9 primes and four precisions; lift to
        # sphere contact modulo p^k when denominators 13 are units.
        tests=0; transformed=0
        for p in [2,3,5,7,11,13,17,23,31]:
            for k in [1,2,4,8]:
                mod=p**k
                w=(0,)*(1+n+4)+(0,)+local_b(p,k)+(1,1,0,0)
                assert len(w)==d-2
                assert (norm2(w)-1)%mod==0 and poly_eval(c['P0_terms'],w)%mod==0
                # Homogeneous projective numerator (0,12,5w) always works,
                # including p=13. Divide by 13 only in Q_p, not Z/13^k.
                X=(0,12)+tuple(5*a for a in w)
                assert (norm2(X)-169)%mod==0 and poly_eval(c['P_terms'],X)%mod==0
                if p!=13:
                    x=tuple((a*pow(13,-1,mod))%mod for a in X)
                    assert (norm2(x)-1)%mod==0 and H_eval(c,x)%mod==0
                    transformed+=1
                tests+=1
        if name=='soluble':
            w=(F(1,4),F(1,4),F(0),F(1,4),F(1,4),F(1,4),F(0),F(1,2),F(0),F(0),F(0),F(0),F(1,2),F(1,4),F(1,4),F(1,4))
            assert len(w)==d-2 and norm2(w)==1 and poly_eval(c['P0_terms'],w)==0
            v=(F(0),F(12,13))+mul(F(5,13),w)
            square=check_square(c,[N,v,neg(N),neg(v)])
            (HERE/'explicit_square.json').write_text(json.dumps(square,indent=2)+'\n')
        records.append({'example':name,'D':d,'P_terms':len(c['P_terms']),'C':C,'M':m,'delta':str(delta),'pole_checks':2,'squarefree_specialization':True,'local_W_and_homogeneous_congruence_checks':tests,'local_affine_congruence_checks_away_from_13':transformed,'rational_square_checked':name=='soluble'})
    report={'gate_identity':'symbolically verified','examples':records,'scope':'Exact regression checks only; the insoluble case and general theorems follow from the manuscript, not a finite enumeration.'}
    (HERE/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__': main()
