#!/usr/bin/env python3
"""One-query modular extraction for rational fixed-spectrum permanents."""
from fractions import Fraction as F
from math import factorial, lcm
import json
from pathlib import Path
from verify_spectral_lift import (permanent_ryser as permanent,
    fixed_spectrum as spectral, lift as block, q_matrices)

def rational_orthogonal(m):
    return dict(q_matrices(m))['orthogonal']

def one_query_extract(qmat,alpha,oracle,radius=F(1,100)):
    """Return per(qmat)^2 using one call oracle(B, alpha).

    qmat must be rational orthogonal. The input to oracle is orthogonal B of
    twice the dimension; its fixed-spectrum matrix has four times the dimension.
    """
    m=len(qmat)
    alpha=F(alpha); radius=F(radius)
    assert alpha and radius>0
    h=lcm(*(x.denominator for row in qmat for x in row))
    a,b=alpha.numerator,alpha.denominator
    d=(4**m)*(b*h)**(4*m)
    upper=(4**m)*(abs(a)*h)**(4*m)*factorial(m)**2
    # q^8>upper, and 1/q is sufficiently small for any requested radius.
    k=max(2,(upper.bit_length()+7)//8)
    scale_target=F(16*m,1)/radius
    target=(scale_target.numerator+scale_target.denominator-1)//scale_target.denominator
    k=max(k,target.bit_length())
    q=1<<k
    c=F(q*q-1,q*q+1);s=F(2*q,q*q+1)
    numer=(q**4-6*q*q+1)**2
    denom=(q*q+1)**4
    assert denom>upper
    bmat=block(qmat,c,s)
    value=oracle(bmat,alpha)
    integer_value=d*(denom**m)*value
    assert integer_value.denominator==1
    inverse=pow(pow(numer,m,denom),-1,denom)
    lead=(integer_value.numerator*inverse)%denom
    recovered=F(lead,d)/(alpha**(4*m))
    return recovered,{"queries":1,"q_bits":q.bit_length(),
        "modulus_bits":denom.bit_length(),"oracle_matrix_order":4*m,
        "integer_integrality":"pass","coefficient_bound":"pass"}

def run():
    checks=[]
    for m in (1,2,3):
        q=rational_orthogonal(m)
        for alpha in (F(1,2),F(1),F(-2,3)):
            got,meta=one_query_extract(q,alpha,
                lambda b,a: permanent(spectral(b,a)))
            assert got==permanent(q)**2
            checks.append({"m":m,"alpha":str(alpha),"exact_result":"pass",**meta})
    return {"status":"all one-query modular extraction checks passed","checks":checks,
            "scope":"Finite exact tests supplement the general proof."}
if __name__=="__main__":
    report=run()
    path=Path(__file__).resolve().parents[1]/"checks"/"one_query_verification.json"
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({"status":"PASS","case_count":len(report["checks"]),"report":str(path)},indent=2))

