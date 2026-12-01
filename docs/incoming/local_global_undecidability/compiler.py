#!/usr/bin/env python3
"""Compile a sparse integral polynomial into the smooth quadratic model.

Usage: python compiler.py input.json > system.json
       python compiler.py --self-test
Input: {"nvars": 2, "terms": [{"coefficient": 1, "exponents": [2,0]}, ...]}
Output: equations are sums of [integer coefficient, list of variable factors].
All names are explicit. Gates can also be evaluated by `extend` over Q or Z/mZ.
This is an executable construction, not a rational-point decision algorithm.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path


class Circuit:
    def __init__(self, base):
        self.base = list(base)
        self.gates = []

    def gate(self, op, *args):
        name = f'g{len(self.gates)}'
        self.gates.append((name, op, args))
        return name

    def const(self, n):
        if n in (-1, 0, 1):
            return self.gate('const', n)
        # Build the absolute value by binary doubling and add bits.
        x = self.gate('const', 1)
        one = self.gate('const', 1)
        for bit in bin(abs(n))[3:]:
            x = self.gate('add', x, x)
            if bit == '1':
                x = self.gate('add', x, one)
        if n < 0:
            x = self.gate('sub', self.gate('const', 0), x)
        return x

    def power(self, x, e):
        if e == 0:
            return self.const(1)
        r = x
        for bit in bin(e)[3:]:
            r = self.gate('mul', r, r)
            if bit == '1':
                r = self.gate('mul', r, x)
        return r

    def polynomial(self, terms, xs):
        result = self.const(0)
        for term in terms:
            c, exps = term['coefficient'], term['exponents']
            if type(c) is not int or len(exps) != len(xs):
                raise ValueError('invalid coefficient or exponent-vector length')
            if any(type(e) is not int or e < 0 for e in exps):
                raise ValueError('exponents must be nonnegative integers')
            if not c:
                continue
            v = self.const(c)
            for x, e in zip(xs, exps):
                if e:
                    v = self.gate('mul', v, self.power(x, e))
            result = self.gate('add', result, v)
        return result


def split_fanout(base, gates, outputs):
    """Each use slot gets a dedicated copy; original gates stay topological."""
    uses = Counter(outputs)
    for _, op, args in gates:
        if op != 'const':
            uses.update(args)
    cursor = Counter()
    new_gates = []

    def copies(a):
        prev = a
        for j in range(1, uses[a]+1):
            nxt = f'{a}_c{j}'
            new_gates.append((nxt, 'copy', (prev,)))
            prev = nxt

    def use(a):
        cursor[a] += 1
        return f'{a}_c{cursor[a]}'

    for a in base:
        copies(a)
    for a, op, args in gates:
        args2 = args if op == 'const' else tuple(use(b) for b in args)
        new_gates.append((a, op, args2))
        copies(a)
    final = [use(a) for a in outputs]
    assert cursor == uses
    return new_gates, final


def gate_equation(a, op, args):
    terms = [[1, [a]]]
    if op == 'const':
        if args[0]:
            terms.append([-args[0], []])
    elif op == 'copy':
        terms.append([-1, [args[0]]])
    elif op in ('add', 'sub'):
        terms += [[-1, [args[0]]], [-1 if op == 'add' else 1, [args[1]]]]
    elif op == 'mul':
        terms.append([-1, list(args)])
    else:
        raise ValueError(op)
    return terms


def compile_polynomial(spec):
    n = spec['nvars']
    if type(n) is not int or n < 0:
        raise ValueError('nvars must be nonnegative')
    xs = [f'x{i}' for i in range(n)]
    base = xs + ['s', 'z', 'u', 'w', 't', 'v']
    c = Circuit(base)
    a = c.polynomial(spec['terms'], xs)
    # g=f^2+s^2, h=(z^3-z-1)(z^2+23), G=h*g.
    g = c.gate('add', c.power(a, 2), c.power('s', 2))
    h1 = c.gate('sub', c.gate('sub', c.power('z', 3), 'z'), c.const(1))
    h2 = c.gate('add', c.power('z', 2), c.const(23))
    G = c.gate('mul', c.gate('mul', h1, h2), g)
    d = c.gate('sub', c.gate('mul', c.const(3), c.power('t', 2)), c.const(1))
    inv_u = c.gate('sub', c.gate('mul', 'u', 'w'), c.const(1))
    inv_d = c.gate('sub', c.gate('mul', d, 'v'), c.const(1))
    y = c.gate('mul', 'u', G)
    F = c.gate('sub', c.gate('sub', c.power('t', 3), 't'), c.power(y, 2))
    gates, outputs = split_fanout(base, c.gates, [inv_u, inv_d, F])
    equations = [gate_equation(*g) for g in gates] + [[[1, [o]]] for o in outputs]
    variables = base + [g[0] for g in gates]
    assert len(variables) - len(equations) == n + 3
    return {'base_variables': base, 'variables': variables, 'gates': gates,
            'outputs': outputs, 'equations': equations, 'relative_dimension': n+3}


def extend(system, values, modulus=None):
    """Evaluate all graph coordinates given base values, not solve constraints."""
    v = dict(values)
    for a, op, args in system['gates']:
        if op == 'const':
            y = args[0]
        elif op == 'copy':
            y = v[args[0]]
        elif op == 'add':
            y = v[args[0]] + v[args[1]]
        elif op == 'sub':
            y = v[args[0]] - v[args[1]]
        elif op == 'mul':
            y = v[args[0]] * v[args[1]]
        else:
            raise ValueError(op)
        v[a] = y if modulus is None else y % modulus
    return v


def equation_value(equation, values, modulus=None):
    y = sum(c * math.prod(values[a] for a in factors) for c, factors in equation)
    return y if modulus is None else y % modulus


def h(z):
    return (z**3-z-1)*(z*z+23)


def mod_root(p):
    return next(z for z in range(p) if h(z) % p == 0)


def poly_value(spec, xs):
    return sum(term['coefficient']*math.prod(x**e for x,e in zip(xs,term['exponents']))
               for term in spec['terms'])


def local_point(spec, p, k):
    """Construct mod p^k point using simple Hensel lifting in t (not in z)."""
    if p < 2 or k < 1:
        raise ValueError('expected prime p and k >= 1')
    z = mod_root(p)
    xs = [0]*spec['nvars']
    G = h(z)*poly_value(spec,xs)**2
    t = 0
    m = p
    for _ in range(1,k):
        F = t**3-t-G*G
        assert F % m == 0
        dt = 3*t*t-1
        t += m*((-(F//m)*pow(dt,-1,p)) % p)
        m *= p
    d = 3*t*t-1
    assert (t**3-t-G*G) % m == 0
    values = {f'x{i}':x for i,x in enumerate(xs)}
    values.update(s=0,z=z,u=1,w=1,t=t,v=pow(d,-1,m))
    return values, m


def validate_structure(system):
    occurrences = Counter()
    for eq in system['equations']:
        seen_monomials = set()
        variables = set()
        for c, factors in eq:
            assert c in (-1, 1) and len(factors) <= 2
            monomial = tuple(sorted(factors))
            assert monomial not in seen_monomials
            seen_monomials.add(monomial)
            variables.update(factors)
        assert len(variables) <= 3
        occurrences.update(variables)
    assert max(occurrences.values(), default=0) <= 3
    # Check the explicit topological order.
    known = set(system['base_variables'])
    for name,op,args in system['gates']:
        assert name not in known
        if op != 'const':
            assert set(args) <= known
        known.add(name)
    assert set(system['outputs']) <= known
    assert known == set(system['variables'])


def primes_up_to(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,math.isqrt(p)+1))]


def self_test():
    cases = [
        {'nvars':2,'terms':[{'coefficient':1,'exponents':[2,0]}, {'coefficient':-1,'exponents':[0,1]}]},
        {'nvars':1,'terms':[{'coefficient':1,'exponents':[2]}, {'coefficient':1,'exponents':[0]}]},
        {'nvars':0,'terms':[]},
        {'nvars':0,'terms':[{'coefficient':-29,'exponents':[]}]},
        {'nvars':1,'terms':[{'coefficient':-1025,'exponents':[37]}, {'coefficient':7,'exponents':[0]}]},
    ]
    primes = primes_up_to(500)
    for i,spec in enumerate(cases):
        system = compile_polynomial(spec)
        validate_structure(system)
        # Compare graph outputs with the direct equations at an arbitrary rational tuple.
        xs = [Fraction(j+2,j+3) for j in range(spec['nvars'])]
        base = dict(zip([f'x{j}' for j in range(len(xs))], xs))
        base.update(s=Fraction(3,2),z=Fraction(2,3),u=Fraction(2),w=Fraction(3),
                    t=Fraction(5,7),v=Fraction(2,5))
        ext = extend(system,base)
        g = poly_value(spec,xs)**2+base['s']**2
        t=base['t']; u=base['u']; d=3*t*t-1
        expected = [u*base['w']-1,d*base['v']-1,t**3-t-u*u*(h(base['z'])*g)**2]
        assert [ext[o] for o in system['outputs']] == expected
        assert all(equation_value(eq,ext)==0 for eq in system['equations'][:-3])
        # Every tested prime, including 2, 3, 23, and exponent 3.
        for p in primes:
            for k in (1,3):
                local,modulus=local_point(spec,p,k)
                values=extend(system,local,modulus)
                assert all(equation_value(eq,values,modulus)==0 for eq in system['equations'])
                assert math.gcd(local['u']*(3*local['t']**2-1)**2,modulus)==1
        print(f'case {i+1}: {len(system["variables"])} variables, {len(system["equations"])} equations; '
              f'passed all {2*len(primes)} modular point checks and exact rational gate comparison')
    # A rational witness for f=x0^2-x1; use nontrivial invertible coordinates.
    system=compile_polynomial(cases[0])
    base=dict(x0=Fraction(2),x1=Fraction(4),s=0,z=5,u=Fraction(3,7),w=Fraction(7,3),t=1,v=Fraction(1,2))
    values=extend(system,base)
    assert all(equation_value(eq,values)==0 for eq in system['equations'])
    print('rational witness check passed; no claim of formal verification or a decision procedure')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',nargs='?',type=Path)
    parser.add_argument('--self-test',action='store_true')
    args=parser.parse_args()
    if args.self_test:
        self_test()
    elif args.input:
        spec=json.loads(args.input.read_text())
        system=compile_polynomial(spec)
        validate_structure(system)
        print(json.dumps(system,indent=2))
    else:
        parser.error('provide input JSON or --self-test')


if __name__=='__main__':
    main()
