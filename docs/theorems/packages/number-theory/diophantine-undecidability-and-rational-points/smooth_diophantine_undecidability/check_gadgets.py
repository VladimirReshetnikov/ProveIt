#!/usr/bin/env python3
"""Finite regression checks for the paper; not a proof of its imported theorems."""
from itertools import product
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path
import json


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def positive_poly(c, v):
    return 1 + c*c + v*v


def local_lift(c, modulus):
    """A deterministic (brute-force) local section on residue rings."""
    assert modulus >= 2
    for v in range(modulus):
        g = positive_poly(c, v)
        if gcd(g, modulus) == 1:
            return v, pow(g, -1, modulus)
    raise AssertionError('no lift')


def check_inverse_gadget():
    integer_checks = 0
    for c, v in product(range(-30, 31), repeat=2):
        g = positive_poly(c, v)
        assert (g == 1) == (c == v == 0)
        assert (Fraction(1, g).denominator == 1) == (c == v == 0)
        integer_checks += 1
    local_cases = 0
    for p in filter(is_prime, range(2, 102)):
        for c in range(p):
            good = [v for v in range(p) if positive_poly(c, v) % p]
            assert len(good) == 1 if p == 2 else len(good) >= p-2
            assert 3*len(good) >= p
            for v in good:
                # Check unique lift and unit inversion modulo p^3.
                vv = v + 2*p + p*p
                cc = c + p + 2*p*p
                g = positive_poly(cc, vv)
                assert (g * pow(g, -1, p**3)) % p**3 == 1
            local_cases += 1
    composite_cases = 0
    for modulus in range(2, 201):
        for c in range(modulus):
            v, y = local_lift(c, modulus)
            assert (positive_poly(c, v)*y) % modulus == 1
            composite_cases += 1
    print(f'Positive inverse: {integer_checks} integer tests, {local_cases} prime-residue tests, '
          f'{composite_cases} residue-ring lifts (moduli 2..200). PASS')


def rho(r):
    return sum(sum(a*a for a in z) == r for z in product(range(-isqrt(r), isqrt(r)+1), repeat=4))


def check_finite_count():
    # A finite toy single-fold predicate; NOT an implementation of the universal P.
    # P(t,w)=0 iff (t,w)=(0,0) or (1,1) over N.
    def P(t, w):
        return (t*(t-1))**2 + (w-t)**2
    def q(z):
        return sum(a*a for a in z)
    def f(b, z0, z1):
        return (b*b + q(z0) + q(z1))*((b-1)**2 + P(q(z0), q(z1))**2)
    blocks = list(product(range(-1, 2), repeat=4))
    zeros = [(b,z0,z1) for b in range(-1, 3) for z0 in blocks for z1 in blocks
             if f(b,z0,z1)==0]
    # All zeros are in this box by the exact description of the two factors.
    expected = 1 + sum(rho(t)*rho(t) for t in (0,1))
    assert len(zeros) == expected == 66
    assert sum(b==0 for b,*_ in zeros) == 1
    assert all(positive_poly(f(b,z0,z1), 0)==1 for b,z0,z1 in zeros)
    print(f'Finite-count formula: toy predicate has {expected} points, including one baseline. PASS')


# Generic finite straight-line compiler: a polynomial is a list of
# (integer coefficient, exponent tuple) with coordinates T,x1,...,xn.
# Output equations are JSON-compatible sparse polynomials, represented as
# [coefficient, list of variable names] terms. Repeated names are powers.
def compile_quadratic(terms, n, e):
    variables = ['T'] + [f'x{i}' for i in range(1,n+1)] + ['v','y']
    equations = [[[1,['T']],[-e,[]]]]
    gates = []
    def gate(op, a, b=None):
        r = 'g'+str(len(gates))
        variables.append(r)
        if op=='const':
            eq = [[1,[r]],[-a,[]]]
        elif op=='add':
            eq = [[1,[r]],[-1,[a]],[-1,[b]]]
        elif op=='mul':
            eq = [[1,[r]],[-1,[a,b]]]
        else:
            raise ValueError(op)
        equations.append(eq)
        gates.append((r,op,a,b))
        return r
    names = variables[:n+1]
    total = gate('const', 0)
    for c, exps in terms:
        assert len(exps)==n+1 and all(k>=0 for k in exps)
        mon = gate('const', c)
        for name, k in zip(names, exps):
            for _ in range(k):
                mon = gate('mul',mon,name)
        total = gate('add',total,mon)
    h=gate('mul',total,total)
    j=gate('mul','v','v')
    one=gate('const',1)
    s=gate('add',gate('add',one,h),j)
    equations.append([[1,['y',s]],[-1,[]]])
    return variables,equations,gates,s


def evaluate_poly(terms, args):
    return sum(c*prod(a**k for a,k in zip(args, exps)) for c,exps in terms)


def graph_point(gates, s, e, xs, v):
    a={'T':e, 'v':v}
    a.update({f'x{i}':x for i,x in enumerate(xs,1)})
    for r,op,j,k in gates:
        a[r] = j if op=='const' else a[j]+a[k] if op=='add' else a[j]*a[k]
    a['y'] = Fraction(1,a[s])
    return a


def eval_eq(eq, point):
    return sum(c*prod(point[x] for x in names) for c,names in eq)


def check_quadratization():
    terms = [(1,(0,2)),(-1,(1,1))]  # f(T,x)=x^2-T*x
    checks=0
    for e in range(5):
        variables, equations, gates, s = compile_quadratic(terms,1,e)
        assert max(len(names) for eq in equations for _,names in eq)<=2
        for x,v in product(range(-3,6),range(-2,3)):
            a=graph_point(gates,s,e,[x],v)
            assert all(eval_eq(eq,a)==0 for eq in equations)
            assert a[s]==positive_poly(evaluate_poly(terms,[e,x]),v)
            assert (a['y'].denominator==1)==(x*(x-e)==0 and v==0)
            checks+=1
    variables, equations, gates, s = compile_quadratic(terms,1,2)
    output={'description':'Example only: f(T,x)=x^2-T*x; T=2. Equation terms are [coefficient, variable-name list].',
            'variables':variables, 'equations':equations, 'output_denominator':s}
    Path(__file__).with_name('example_quadratic.json').write_text(json.dumps(output,indent=2)+'\n')
    print(f'Quadratic compiler: {checks} graph evaluations; example_quadratic.json emitted. PASS')


def lift_s(t,p,k):
    """Hensel solve s^3-s=t^2, s=0 mod p, with t=0 mod p."""
    assert t%p==0
    s=0
    power=p
    for _ in range(1,k):
        hits=[s+j*power for j in range(p) if ((s+j*power)**3-(s+j*power)-t*t)%(power*p)==0]
        assert len(hits)==1
        s=hits[0]
        power*=p
    assert (s**3-s-t*t)%(p**k)==0
    assert (s*s-1)%p
    return s


def check_elliptic_local():
    unit_cases=0
    for p in filter(is_prime,range(11,102)):
        # Enumerate nonzero-t points modulo p (the theorem uses Hasse).
        pts=[(s,t) for s in range(p) for t in range(1,p) if (t*t-s**3+s)%p==0]
        assert pts
        s,t=pts[0]
        assert (s*s-1)%p
        for c in range(1,p):
            u=c*pow(t,-1,p)%p
            assert u and (t*u-c)%p==0
            unit_cases+=1
    small_cases=0
    for p in filter(is_prime,range(2,32)):
        for k in (2,3):
            for j in range(p):
                t=p*j
                s=lift_s(t,p,k)
                assert (s*s-1)%p
                small_cases+=1
    print(f'Elliptic local gadget: {unit_cases} unit lifts mod p; {small_cases} Hensel checks. PASS')


if __name__=='__main__':
    check_inverse_gadget()
    check_finite_count()
    check_quadratization()
    check_elliptic_local()
    print('All finite checks passed. Universal representation and undecidability are proved/assumed in the paper, not computationally tested.')
