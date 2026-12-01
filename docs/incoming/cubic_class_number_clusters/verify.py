#!/usr/bin/env python3
"""Exact finite checks for the manuscript; not a verification of its asymptotic theorems."""
import json
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
import sympy as sp

T, x = sp.symbols('T x')
f = x**3-T*x**2-(T+1)*x+1
D = T**4+10*T**3+31*T**2+30*T-23

def d(t): return t**4+10*t**3+31*t**2+30*t-23

def cubic(t,y): return y**3-t*y**2-(t+1)*y+1

def prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    return all(n % j for j in range(3,isqrt(n)+1,2))

def root_counts(p):
    counts=[0]*p
    for y in range(1,p-1):
        a=(y**3-y+1)*pow(y*(y+1),-1,p)%p
        counts[a]+=1
    assert sum(counts)==p-2
    if p<=43:
        assert counts==[sum(cubic(a,y)%p==0 for y in range(p)) for a in range(p)]
    return counts

assert sp.expand(sp.discriminant(f,x)-D)==0
assert sp.discriminant(D,T)==-2**14*7**3
assert sp.Poly(D,T,modulus=3).is_irreducible
assert sp.expand(f.subs(x,-1-sp.Symbol('y'))-(1-(T+2)*sp.Symbol('y')-(T+3)*sp.Symbol('y')**2-sp.Symbol('y')**3))==0
for s in range(4,4097):
    assert cubic(s,s)<0<cubic(s,s+2)
    assert cubic(s,Fraction(1,2*s))>0>cubic(s,Fraction(2,s))
    assert cubic(s,-1-Fraction(2,s))<0<cubic(s,-1-Fraction(1,2*s))
    assert d(s)>=s**4

shift=210
res=int(sp.resultant(D,D.subs(T,T+shift),T))
rf={2:8,3:4,5:4,7:6,17:1,23:2,2333329:1,21133009:2}
assert prod(p**e for p,e in rf.items())==res
assert all(prime(p) for p in rf)
Q=prod(rf)
disc_a,disc_b=d(1025),d(1235)
assert disc_a==414737*2687521==1114614396977
assert disc_b==2345195148377
assert all(prime(p) for p in [414737,2687521,disc_b])
assert gcd(disc_a,disc_b)==gcd(disc_a*disc_b,Q)==1
records=[]
for p in [2,3,5,7,11,13,17,19,23,29,31,43,101,1009,10007]:
    assert prime(p)
    n=root_counts(p)
    row={'prime':p,'root_count_sum':sum(n),'divides_Q':Q%p==0}
    if Q%p:
        roots=[{a for a in range(p) if d(a+s)%p==0} for s in (0,shift)]
        assert not roots[0]&roots[1]
        for s,R in zip((0,shift),roots):
            for a in R:
                assert (4*(a+s)**3+30*(a+s)**2+62*(a+s)+30)%p
        m=sum(map(len,roots))
        assert m<=8
        row['forbidden_mod_p_squared']=m
        if p<=101:
            assert m==sum(d(a)*d(a+shift)%(p*p)==0 for a in range(p*p))
        c=Counter((n[a],n[(a+shift)%p]) for a in range(p) if a not in roots[0]|roots[1])
        assert sum(c.values())==p-m
        assert all(u in (0,1,3) and v in (0,1,3) for u,v in c)
        if p>=1009:
            assert all(c[k]>0 for k in product((0,1,3),repeat=2))
        row['unramified_type_counts_by_number_of_roots']={f'{u},{v}':v0 for (u,v),v0 in sorted(c.items())}
    records.append(row)

out={'status':'PASS','scope':'Exact finite checks only; no numerical class numbers, asymptotic proof verification, or Lean verification.',
     'sympy_version':sp.__version__,'root_bracket_integer_parameters_checked':[4,4096],
     'quartic_discriminant':int(sp.discriminant(D,T)),'irreducible_mod_3':True,
     'two_field_example':{'shift':shift,'resultant':res,'resultant_factorization':rf,'Q':Q,'parameter':1025,'discriminants':[disc_a,disc_b], 'factorizations':[[414737,2687521],[disc_b]]},
     'local_checks':records}
print(json.dumps(out,indent=2))
