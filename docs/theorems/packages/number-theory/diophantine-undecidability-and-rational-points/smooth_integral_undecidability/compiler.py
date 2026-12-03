#!/usr/bin/env python3
"""Compile an integer polynomial P(E,K,U1,...,Ur) to the paper's fixed-degree graph.

Input JSON: {"witnesses": r, "terms": [{"c": integer, "exps": [e,k,u1,...,ur]}, ...]}.
All exponent entries are nonnegative integers. The output is a symbolic
straight-line residual system; no single-fold polynomial is assumed built in.
Requires only Python 3.10+ standard library.
"""
from dataclasses import dataclass
from itertools import product
from math import isqrt
import argparse
import json
from pathlib import Path

Operand = int | str

@dataclass(frozen=True)
class Gate:
    name: str
    op: str
    a: Operand
    b: Operand

    def text(self):
        return f"{self.name} - (({self.a}) {self.op} ({self.b}))"

    def value(self, assignment):
        a, b = (assignment[t] if isinstance(t, str) else t for t in (self.a, self.b))
        if self.op == '+': return a + b
        if self.op == '-': return a - b
        if self.op == '*': return a * b
        raise ValueError(self.op)

class Compiler:
    def __init__(self, spec):
        self.r = spec['witnesses']
        assert type(self.r) is int and self.r >= 0
        self.blocks = [[f'z{j}_{i}' for i in range(4)] for j in range(self.r + 1)]
        self.z = [t for block in self.blocks for t in block]
        self.w = [f'w{i}' for i in range(4)]
        self.gates = []
        # All sums of four squares and all polynomial monomials are evaluated
        # by ordinary division-free gates. Only the final output is constrained.
        args = ['E'] + [self.sum([self.gate('*', t, t) for t in block]) for block in self.blocks]
        terms = []
        for term in spec['terms']:
            c, exps = term['c'], term['exps']
            assert type(c) is int and len(exps) == self.r + 2
            assert all(type(i) is int and i >= 0 for i in exps)
            v = c
            for x, exp in zip(args, exps):
                if exp:
                    v = self.gate('*', v, self.power(x, exp))
            terms.append(v)
        q = self.sum(terms)
        self.output = self.gate('*', 's', q)

    def gate(self, op, a, b):
        name = f'v{len(self.gates)}'
        self.gates.append(Gate(name, op, a, b))
        return name

    def sum(self, xs):
        ans = 0
        for x in xs:
            ans = self.gate('+', ans, x)
        return ans

    def power(self, x, n):
        result = 1
        while n:
            if n & 1:
                result = self.gate('*', result, x)
            n >>= 1
            if n:
                x = self.gate('*', x, x)
        return result

    @property
    def coords(self):
        return ['s'] + self.z + [g.name for g in self.gates] + self.w

    def residual_text(self):
        return (['s*(s-1)', '(1-B)*(1-s)'] + [f'(1-s)*{z}' for z in self.z]
                + [g.text() for g in self.gates] + [self.output])

    def canonical(self, e, b, s, z):
        assert len(z) == len(self.z)
        a = {'E': e, 'B': b, 's': s, **dict(zip(self.z, z))}
        for g in self.gates:
            a[g.name] = g.value(a)
        a.update(dict.fromkeys(self.w, 0))
        a['y'] = 1
        return a

    def residuals(self, a):
        s, b = a['s'], a['B']
        return ([s*(s-1), (1-b)*(1-s)] + [(1-s)*a[z] for z in self.z]
                + [a[g.name] - g.value(a) for g in self.gates] + [a[self.output]])

    def F(self, a):
        return 1 + sum(t*t for t in self.residuals(a)) + sum(a[w]**2 for w in self.w)

    def G(self, a):
        return a['y'] * self.F(a) - 1

    def baseline(self, e):
        return self.canonical(e, 1, 0, [0]*len(self.z))

    def local_point_mod(self, e, b, m):
        assert m >= 2
        a = {'E': e, 'B': b, **dict.fromkeys(self.coords, 0), 's': 1, 'y': 1}
        c = sum(t*t for t in self.residuals(a))
        a.update(zip(self.w, four_squares_mod(-c, m)))
        assert self.G(a) % m == 0
        return a

    def symbolic(self):
        residuals = self.residual_text()
        names = [f'a{i}' for i in range(len(residuals))]
        return {
            'parameters': ['E','B'],
            'coordinates': self.coords + ['y'],
            'degree_bound': 5,
            'quadratic_residuals': dict(zip(names, residuals)),
            'hypersurface': 'y*(1+' + '+'.join(f'({r})^2' for r in residuals)
                            + '+' + '+'.join(f'{w}^2' for w in self.w) + ')-1 = 0',
            'quadratic_complete_intersection': [f'{name}-({r})=0' for name,r in zip(names,residuals)]
                    + ['t-1-'+'-'.join(f'{name}^2' for name in names+self.w)+'=0','y*t-1=0'],
        }


def four_squares_mod(n, m):
    # Pair-sum lookup: O(m^2) time, O(m) memory. Not a polynomial-in-log(m) claim.
    pairs = {}
    for x, y in product(range(m), repeat=2):
        pairs.setdefault((x*x + y*y) % m, (x,y))
    for v, pair in pairs.items():
        other = pairs.get((n-v) % m)
        if other is not None:
            return pair + other
    raise AssertionError('Contradicts four-square theorem')


def r4(n):
    if n < 0: return 0
    b = isqrt(n)
    return sum(sum(v*v for v in z) == n for z in product(range(-b,b+1), repeat=4))


def brute_count(compiler, e, b, radius):
    # Only canonical gates, w=0, y=1 can occur at global integer points.
    # The test box bounds base z only; gate values need not lie in this box.
    count = 0
    for s in (0,1):
        for z in product(range(-radius,radius+1), repeat=len(compiler.z)):
            a = compiler.canonical(e,b,s,z)
            count += compiler.G(a) == 0
    return count


def self_test():
    # P(E,K,U)=(K-E)^2+(U-1)^2; unique witness U=1, one k per e.
    spec = {'witnesses':1,'terms': [
        {'c':1,'exps':[0,2,0]}, {'c':-2,'exps':[1,1,0]},
        {'c':1,'exps':[2,0,0]}, {'c':1,'exps':[0,0,2]},
        {'c':-2,'exps':[0,0,1]}, {'c':1,'exps':[0,0,0]}]}
    c = Compiler(spec)
    for e in range(3):
        for b in (0,1):
            n = brute_count(c,e,b,1)  # e=0,1,2 all representations fit
            expected = b + r4(e)*r4(1)
            assert n == expected, (e,b,n,expected)
            print(f'positive example: E={e}, B={b}: {n} integral points (expected {expected})')
    # No natural zero: P(E,K)=K+1.
    empty = Compiler({'witnesses':0,'terms':[{'c':1,'exps':[0,1]},{'c':1,'exps':[0,0]}]})
    for b in (0,1):
        assert brute_count(empty,0,b,2) == b
        print(f'empty-section example B={b}: {b} integral points (proof: K+1>0)')
    # Two allowed k values, with unique empty witness tuple.
    two = Compiler({'witnesses':0,'terms':[{'c':1,'exps':[0,2]},
              {'c':-3,'exps':[0,1]},{'c':2,'exps':[0,0]}]})
    for b in (0,1):
        assert brute_count(two,0,b,1) == b+r4(1)+r4(2)
    print('two-element section counts verified')
    for cc in (c,empty,two):
        for e,b in product(range(3),(0,1)):
            assert cc.G(cc.baseline(e)) == 0
            for m in range(2,65):
                a=cc.local_point_mod(e,b,m)
                assert a['s']==a['y']==1 and cc.G(a)%m==0
    print('local witnesses verified for all moduli 2..64, 3 examples, E=0..2, B=0,1')
    # Tampering with a gate, y, or padding excludes the default integral point.
    a=c.baseline(4)
    for v in (c.gates[0].name, 'y', c.w[0]):
        bad=dict(a); bad[v]+=1
        assert c.G(bad)!=0
    print('gate, reciprocal and padding tampering checks passed')
    print('All finite tests passed; this is not a proof of the upstream single-fold theorem.')
    return spec


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('spec', nargs='?', type=Path)
    parser.add_argument('--self-test',action='store_true')
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    if args.self_test:
        spec=self_test()
    elif args.spec:
        spec=json.loads(args.spec.read_text())
    else:
        parser.error('supply a JSON polynomial or --self-test')
    if args.output or not args.self_test:
        s=json.dumps(Compiler(spec).symbolic(),indent=2)+'\n'
        if args.output: args.output.write_text(s)
        else: print(s,end='')

if __name__=='__main__':
    main()
