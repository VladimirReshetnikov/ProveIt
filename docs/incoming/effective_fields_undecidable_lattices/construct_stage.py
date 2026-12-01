#!/usr/bin/env python3
"""Exact CRT certificates for the symmetric-extension lemma in paper.tex.

Requires Python 3.10+ and SymPy. All checks are exact. This script does not
compute the infinite field or decide the unbounded lattice-existence problem.
The finite sample stages use a short hand-selected list of polynomials/groups.
The paper specifies the exhaustive enumerations for the infinite tower.
"""
from __future__ import annotations
import argparse
import itertools
import json
from pathlib import Path
import warnings
import sympy as s
from sympy.ntheory.modular import crt
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings('ignore', category=SymPyDeprecationWarning)
X = s.Symbol('x')

def ipoly(coeff):
    return s.Poly.from_list([int(c) for c in coeff], X, domain=s.ZZ)

def coeff(p):
    return [int(c) for c in p.all_coeffs()]

def modpoly(p, prime):
    return s.Poly(p.as_expr(), X, modulus=prime)

def vp(a, p):
    a = abs(int(a))
    assert a != 0
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v

def good_discriminant_factor(poly):
    """Primes not dividing this integer are unramified in the splitting field."""
    z = ipoly(poly).sqf_part()
    if z.degree() <= 0:
        return 1
    return abs(int(z.LC() * z.discriminant()))

def primes_after(d, forbidden=(), avoid_factor=1):
    p = int(s.nextprime(d))
    while True:
        if p not in forbidden and avoid_factor % p != 0:
            yield p
        p = int(s.nextprime(p))

def irreducible(p, n):
    """Brute-force monic irreducible over F_p; no random choices."""
    for higher in itertools.product(range(p), repeat=n-1):
        for c in range(1, p):
            z = s.Poly.from_list([1, *higher, c], X, modulus=p)
            if z.is_irreducible:
                return ipoly(coeff(z))
    raise AssertionError('finite field existence theorem failed')

def roots_template(d):
    return ipoly([1]) if not d else s.Poly(s.prod(X-j for j in range(1,d+1)), X, domain=s.ZZ)

def real_sign_check(f, T):
    for j in range(1, f.degree()+1):
        a = s.Rational(T*(4*j-1), 4)
        b = s.Rational(T*(4*j+1), 4)
        if f.eval(a)*f.eval(b) >= 0:
            return False
    return True

def build_stage(d, split_primes, excluded_polys):
    assert d >= 3
    split_primes = sorted(set(map(int, split_primes)))
    assert all(s.isprime(p) for p in split_primes)
    avoid = 1
    for g in excluded_polys:
        avoid *= good_discriminant_factor(g)
    r = next(primes_after(d, split_primes, avoid))
    # The two Frobenius test primes need not avoid the old discriminants.
    pgen = primes_after(d, [*split_primes,r])
    p, q = next(pgen), next(pgen)
    fp = irreducible(p,d)
    fq = irreducible(q,d-1)*ipoly([1,0])
    fr = s.Poly(X**2*s.prod(X-a for a in range(1,d-1))+r, X, domain=s.ZZ)
    template = roots_template(d)
    local = []
    mods = [p,q,r*r]
    targets = [fp,fq,fr]
    for ell in split_primes:
        v = max(vp(template.diff().eval(j),ell) for j in range(1,d+1))
        e = 2*v+1
        local.append({'prime':ell, 'exponent':e})
        mods.append(ell**e)
        targets.append(template)
    residues = [int(crt(mods,[int(g.nth(k)) for g in targets])[0]) for k in range(d)]
    M = int(s.prod(mods))
    T = 1
    while True:
        base = s.Poly(s.prod(X-j*T for j in range(1,d+1)),X,domain=s.ZZ)
        correction = sum(((residues[k]-int(base.nth(k))) % M)*X**k for k in range(d))
        f = s.Poly(base.as_expr()+correction,X,domain=s.ZZ)
        if real_sign_check(f,T):
            break
        T *= 2
    c = {'degree':d,'p':p,'q':q,'r':r,'split':local,'T':T,'f':coeff(f),
         'excluded_polys':excluded_polys,'discriminant':str(int(f.discriminant()))}
    verify(c)
    return c

def verify(c):
    d,p,q,r,T = (int(c[k]) for k in ('degree','p','q','r','T'))
    f = ipoly(c['f'])
    assert d>=3 and f.degree()==d and f.LC()==1
    split = [int(z['prime']) for z in c['split']]
    assert len(set([p,q,r,*split]))==3+len(split)
    assert all(s.isprime(a) for a in [p,q,r,*split])
    assert min(p,q,r)>d and T>0
    assert all(good_discriminant_factor(z)%r != 0 for z in c['excluded_polys'])
    assert modpoly(f,p).is_irreducible
    assert sorted((g.degree(),e) for g,e in modpoly(f,q).factor_list()[1])==[(1,1),(d-1,1)]
    target=s.Poly(X**2*s.prod(X-a for a in range(1,d-1)),X,modulus=r)
    assert modpoly(f,r)==target
    assert vp(f.eval(0),r)==1
    assert real_sign_check(f,T)
    template=roots_template(d)
    for z in c['split']:
        ell,e=int(z['prime']),int(z['exponent'])
        v=max(vp(template.diff().eval(j),ell) for j in range(1,d+1))
        assert e>=2*v+1
        assert all((int(f.nth(k))-int(template.nth(k)))%(ell**e)==0 for k in range(d+1))
        # Direct Hensel hypotheses and disjointness of the root neighborhoods.
        for j in range(1,d+1):
            w=vp(f.diff().eval(j),ell)
            assert w<=v and int(f.eval(j))%(ell**e)==0 and e>2*w
            for k in range(1,j):
                assert vp(j-k,ell)<e-w
    assert int(c['discriminant'])==int(f.discriminant())
    assert vp(f.discriminant(),r)==1  # redundant check, follows from local model
    return True

def samples():
    # Illustrative finite prefix (not the first terms of the exhaustive schedule).
    exclusions=[]
    stages=[]
    for i,(d,g,b) in enumerate([(3,'C2',[1,0,-2]),(3,'S3',[1,0,1]),
                                 (4,'V4',[1,0,-3]),(3,'C3',[1,1,1])],1):
        exclusions.append(b)
        c=build_stage(d,list(s.primerange(1,20))[:i],exclusions.copy())
        c['sample_group']=g
        stages.append(c)
        exclusions.append(c['f'])
    return stages

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--output',default='sample_certificates.json')
    a.add_argument('--verify',metavar='JSON')
    args=a.parse_args()
    if args.verify:
        cs=json.loads(Path(args.verify).read_text())
    else:
        cs=samples()
        Path(args.output).write_text(json.dumps(cs,indent=2)+'\n')
    for i,c in enumerate(cs,1):
        verify(c)
        print(f"stage {i}: {c.get('sample_group','?')} <= S_{c['degree']}; "
              f"p={c['p']}, q={c['q']}, r={c['r']}, "
              f"split={[z['prime'] for z in c['split']]}, T={c['T']}; PASS")
        print('  f =',ipoly(c['f']).as_expr())
    print('All finite CRT, real-root, Frobenius, and local Hensel checks passed.')
    print('This verifies finite certificates, not the imported undecidability theorem.')

if __name__=='__main__':
    main()
