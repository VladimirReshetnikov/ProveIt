#!/usr/bin/env python3
"""Exact finite checks for thermal_degrees.tex; Python 3 standard library only.

The surrogate Q(e,a,y)=(y*y-a)**2+(e-1)**2 represents square numbers at
e=1 and the empty set at other e. It is DECIDABLE, not the universal
single-fold polynomial. These checks do not prove uncomputability.
Run: python3 verify_thermal.py
Writes verification_results.json beside this script.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from pathlib import Path
import json


def constraint(e, a, y):
    return (y*y-a)**2+(e-1)**2


def energy(e, s, a, y):
    length = a+y
    return (s-1)**2*length+s*s*(4*(a+1)+(1+length)*constraint(e,a,y))


def exceptional(e, s, a, y):
    return s == 1 and constraint(e,a,y) == 0


def member(e, a):
    return e == 1 and isqrt(a)**2 == a


# Sparse polynomial arithmetic: exponents are ordered (e,s,a,y).
def add(p,q):
    r=dict(p)
    for exp,c in q.items():
        r[exp]=r.get(exp,0)+c
        if r[exp]==0:
            del r[exp]
    return r


def scale(p,c):
    return {e:v*c for e,v in p.items() if v*c}


def mul(p,q):
    r={}
    for a,x in p.items():
        for b,y in q.items():
            c=tuple(i+j for i,j in zip(a,b))
            r[c]=r.get(c,0)+x*y
    return {e:c for e,c in r.items() if c}


def polynomial_check():
    one={(0,0,0,0):1}
    variables=[]
    for i in range(4):
        exp=[0]*4
        exp[i]=1
        variables.append({tuple(exp):1})
    e,s,a,y=variables
    y2_minus_a=add(mul(y,y),scale(a,-1))
    e_minus_one=add(e,scale(one,-1))
    q=add(mul(y2_minus_a,y2_minus_a),mul(e_minus_one,e_minus_one))
    length=add(a,y)
    s_minus_one=add(s,scale(one,-1))
    h=add(mul(mul(s_minus_one,s_minus_one),length),
          mul(mul(s,s),add(scale(add(a,one),4),mul(add(one,length),q))))
    assert max(map(sum,q)) == 4
    assert max(map(sum,h)) == 7
    count=0
    for values in product(range(3),repeat=4):
        expanded=sum(c*__import__('functools').reduce(
            lambda v,p:v*p,(x**k for x,k in zip(values,exp)),1)
                     for exp,c in h.items())
        assert expanded == energy(*values)
        count+=1
    return {"constraint_degree":4,"hamiltonian_degree":7,
            "expanded_monomials":len(h),"exact_evaluations":count}


def branch_checks():
    count=0
    for e in range(3):
        for s,a,y in product(range(13),repeat=3):
            h=energy(e,s,a,y)
            assert isinstance(h,int) and h>=0
            assert (h==0)==(s==a==y==0)
            if exceptional(e,s,a,y):
                assert h==4*(a+1)
            else:
                assert h>=s+a+y
            # The explicit bounded perturbation has norm1/4.
            v=F(1 if (s+a+y)%2==0 else -1,4)
            shifted=F(h)+v
            if s+a+y:
                assert shifted-F(1,4)>=F(1,2)
            # mu=1/2; ground gap is exactly3/2.
            reg=F(h)+F(s+a+y,2)
            if s+a+y:
                assert reg>=F(3,2)
            count+=1
        assert energy(e,0,1,0)==1
    return {"occupation_tuples_checked":count,
            "perturbation_bound":"1/4","certified_perturbed_gap":"1/2",
            "regularization_mu":"1/2","regularized_gap":"3/2"}


def multiplicity_checks(max_energy=40):
    # For this surrogate, exceptional states of h<=E also have N<=E.
    # Enumerate an independently sized full box and compare counts.
    tests=0
    for e in range(3):
        full=Counter()
        background=Counter()
        for s,a,y in product(range(max_energy+1),repeat=3):
            h=energy(e,s,a,y)
            if h<=max_energy:
                full[h]+=1
            if s+a+y<=max_energy and not exceptional(e,s,a,y):
                if h<=max_energy:
                    background[h]+=1
        running=0
        for k in range(max_energy+1):
            correction=int(k>=4 and k%4==0 and member(e,k//4-1))
            assert full[k]==background[k]+correction
            assert full[k]>=1
            running+=full[k]
            assert running<=comb(k+3,3)+k//4
            tests+=1
    return {"energy_cutoff":max_energy,"multiplicity_and_count_checks":tests}


def dyadic_weight(exponent,cap=192):
    """Certified lower value; omission error is at most2**(-cap)."""
    if exponent>cap:
        return F(0),F(1,2**cap)
    return F(1,2**exponent),F(0)


def thermal_interval(e,box=40,a_cutoff=40,cap=192):
    # beta=log2. Never form enormous denominators2**h for large h.
    b_lower=F(0)
    b_rounding=F(0)
    for s,a,y in product(range(box+1),repeat=3):
        if not exceptional(e,s,a,y):
            term,err=dyadic_weight(energy(e,s,a,y),cap)
            b_lower+=term
            b_rounding+=err
    q=F(1,2)
    b_tail=3*q**(box+1)/(1-q)**3
    a_lower=sum((q**(4*(a+1)) for a in range(a_cutoff+1) if member(e,a)),F(0))
    a_tail=(q**(4*(a_cutoff+2))/(1-q**4)) if e==1 else F(0)
    z_lower=b_lower+a_lower
    z_upper=z_lower+b_rounding+b_tail+a_tail
    assert z_upper>=z_lower>0
    assert z_upper-z_lower<F(1,10**10)
    return {"e":e,"beta":"log(2)","box_cutoff":box,
            "exceptional_index_cutoff":a_cutoff,
            "lower_exact":str(z_lower),"upper_exact":str(z_upper),
            "lower_decimal":float(z_lower),"upper_decimal":float(z_upper),
            "certified_interval_width":float(z_upper-z_lower)}


def positive_mass_checks():
    support={0,2,5,9}
    enumeration=[9,2,0,5]  # Deliberately out of index order.
    weights=lambda a:F(1,2**(a+1))
    total=sum((weights(a) for a in support),F(0))
    records=[]
    for target in range(14):
        seen=set()
        partial=F(0)
        answer=None
        for stage in range(len(enumeration)+1):
            if target in seen:
                answer=True
                break
            if total-partial<weights(target):
                answer=False
                break
            if stage<len(enumeration):
                a=enumeration[stage]
                seen.add(a)
                partial+=weights(a)
        assert answer==(target in support)
        records.append({"target":target,"answer":answer,"enumerated_terms":len(seen)})
    return {"support":sorted(support),"enumeration_order":enumeration,
            "total_mass_exact":str(total),"decisions":records}


def main():
    result={
        "scope":"Finite exact checks for a decidable surrogate; not a proof or computation of the universal halting instance.",
        "polynomial":polynomial_check(),
        "branches":branch_checks(),
        "multiplicities":multiplicity_checks(),
        "certified_surrogate_traces":[thermal_interval(e) for e in (0,1,2)],
        "positive_mass_lemma":positive_mass_checks(),
    }
    target=Path(__file__).with_name('verification_results.json')
    target.write_text(json.dumps(result,indent=2)+'\n')
    print('All exact finite checks passed.')
    print('Degree bound: 7. Branch tuples:',result['branches']['occupation_tuples_checked'])
    print('Multiplicity/count checks:',result['multiplicities']['multiplicity_and_count_checks'])
    for item in result['certified_surrogate_traces']:
        print('Surrogate e=%d: Z(log2) in [%.12f, %.12f]'%
              (item['e'],item['lower_decimal'],item['upper_decimal']))
    print('Detailed results:',target)


if __name__=='__main__':
    main()
