#!/usr/bin/env python3
"""Exact finite checks for the sampling identity; these are examples, not its proof."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

def add(x, y):
    return tuple(a+b for a,b in zip(x,y))

def scale(c, x):
    return tuple(c*a for a in x)

def U(a,b,x):
    # X^a Z^b, with X exchanging coordinates and Z=diag(1,-1).
    y=(x[0], (-1)**b*x[1])
    return y[::-1] if a else y

def Uinv(a,b,x):
    y=x[::-1] if a else x
    return (y[0], (-1)**b*y[1])

def abs_p(x,p):
    if not x:
        return F(0)
    n,d=x.numerator,x.denominator
    e=0
    while n%p==0:
        n//=p
        e+=1
    while d%p==0:
        d//=p
        e-=1
    return F(p)**(-e)

def sample(x,p):
    return max(abs_p(Uinv(a,b,x)[0],p) for a,b in product(range(2),repeat=2))

def norm(x,p):
    return max(abs_p(x[0]+x[1],p),abs_p(x[0]-x[1],p))

def main():
    values=sorted(set(F(n,d) for n in range(-4,5) for d in (1,2,3)))
    vectors=list(product(values,repeat=2))
    # Check the complete rank-one reconstruction identity, over Q.
    count=0
    for x,y in product(vectors,repeat=2):
        rhs=(F(0),F(0))
        for a,b in product(range(2),repeat=2):
            rhs=add(rhs,scale(Uinv(a,b,y)[0]/2,U(a,b,x)))
        assert rhs==scale(x[0],y)
        count+=1
    # An independent invariant norm, in good residue characteristics.
    for p in (3,5,7):
        for x in vectors:
            assert sample(x,p)==norm(x,p)
            for a,b in product(range(2),repeat=2):
                assert norm(U(a,b,x),p)==norm(x,p)
    # The inverse-dimension integrality hypothesis really matters.
    x,y=(F(1),F(0)),(F(1),F(1))
    bad_lhs=sample(x,2)*norm(y,2)
    bad_rhs=sample(y,2)*norm(x,2)
    assert bad_lhs!=bad_rhs
    result={
        "arithmetic":"exact rational arithmetic",
        "vector_count":len(vectors),
        "schur_identity_pairs":count,
        "good_primes":[3,5,7],
        "good_prime_sampling_checks":3*len(vectors),
        "bad_prime":2,
        "bad_prime_left":str(bad_lhs),
        "bad_prime_right":str(bad_rhs),
        "meaning":"Examples corroborate the identity and exhibit failure when the dimension is not a valuation unit; the general theorem is proved in the report and partially formalized in Lean."
    }
    out=Path(__file__).resolve().parents[1]/'evidence'/'finite_sampling_checks.json'
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
