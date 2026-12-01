#!/usr/bin/env python3
"""Sparse quadratic compiler for the cubic-cover reduction.
Input: {"n": n, "terms": [[integer_coefficient, [e_1,...,e_n]], ...]}.
No external dependencies for compilation or modular witness construction.
"""
from __future__ import annotations
import argparse
from collections import Counter
from functools import reduce
from operator import mul
import json


def normalize(spec):
    n = spec['n']
    if type(n) is not int or n < 0:
        raise ValueError('n must be a nonnegative integer')
    terms = Counter()
    for c, exps in spec['terms']:
        if type(c) is not int or len(exps) != n or any(type(e) is not int or e < 0 for e in exps):
            raise ValueError('invalid monomial')
        terms[tuple(exps)] += c
    return n, [(c, e) for e, c in sorted(terms.items()) if c]


class Compiler:
    def __init__(self, spec):
        self.n, self.terms = normalize(spec)
        self.inputs = [f'x{i}' for i in range(self.n)] + ['z1', 'z2', 't', 'u']
        self.steps = []
        self.tail = {x: x for x in self.inputs}
        self.zero = self.emit('zero')
        self.one = self.emit('one')
        f = self.zero
        for c, exps in self.terms:
            mon = self.one
            for x, e in zip(self.inputs[:self.n], exps):
                if e:
                    mon = self.emit('mul', mon, self.power(x, e))
            mon = self.emit('mul', self.integer(c), mon)
            f = self.emit('add', f, mon)
        self.f = f
        h = self.emit('add', self.emit('mul', f, f), self.emit('mul', 'z1', 'z1'))
        h = self.emit('add', h, self.emit('mul', 'z2', 'z2'))
        self.P = self.emit('mul', self.integer(4), h)
        self.emit('inv', 't')  # Enforce t != 0.
        self.v = self.emit('mul', 't', self.P)
        d = self.emit('add', self.one, self.emit('mul', self.v, self.v))
        b = self.emit('inv', d)  # Enforce denominator != 0.
        self.y = self.emit('mul', self.v, b)
        w = self.emit('mul', 'u', 'u')
        h = self.emit('mul', 'u', w)
        self.final = (self.take(self.y), self.take(h), self.take('u'))

    def fresh(self, op, args):
        out = f'w{len(self.steps)}'
        self.steps.append((out, op, tuple(args)))
        return out

    def take(self, logical):
        # A copy chain gives every coordinate at most one consuming equation
        # in addition to its defining equation and its next copy equation.
        src = self.tail[logical]
        self.tail[logical] = self.fresh('copy', (src,))
        return src

    def emit(self, op, *logical_args):
        args = tuple(self.take(a) for a in logical_args)
        out = self.fresh(op, args)
        self.tail[out] = out
        return out

    def integer(self, c):
        if c < 0:
            return self.emit('sub', self.zero, self.integer(-c))
        q = self.zero
        for bit in bin(c)[2:]:
            q = self.emit('add', q, q)
            if bit == '1':
                q = self.emit('add', q, self.one)
        return q

    def power(self, a, e):
        r = self.one
        while e:
            if e & 1:
                r = self.emit('mul', r, a)
            e >>= 1
            if e:
                a = self.emit('mul', a, a)
        return r

    def equations(self):
        ans = []
        for out, op, args in self.steps:
            if op == 'zero':
                eq = [(1, [out])]
            elif op == 'one':
                eq = [(1, [out]), (-1, [])]
            elif op == 'copy':
                eq = [(1, [out]), (-1, [args[0]])]
            elif op == 'add':
                eq = [(1, [out]), (-1, [args[0]]), (-1, [args[1]])]
            elif op == 'sub':
                eq = [(1, [out]), (-1, [args[0]]), (1, [args[1]])]
            elif op == 'mul':
                eq = [(1, [out]), (-1, list(args))]
            elif op == 'inv':
                eq = [(1, [out, args[0]]), (-1, [])]
            else:
                raise AssertionError(op)
            ans.append(eq)
        y, h, u = self.final
        ans.append([(1, [y, y]), (-1, [h]), (1, [u])])
        return ans

    @property
    def variables(self):
        return self.inputs + [s[0] for s in self.steps]

    def result(self):
        return {'variables': self.variables, 'equations': self.equations(),
                'dimension': self.n + 3, 'base_inputs': self.inputs[:-1],
                'root_input': 'u', 'source_value': self.f, 'P': self.P,
                'v': self.v, 'y': self.y}

    def evaluate(self, inputs, one=1, zero=0, inverse=None, reduce_value=lambda x: x):
        if inverse is None:
            inverse = lambda x: one / x
        a = dict(inputs)
        if set(a) != set(self.inputs):
            raise ValueError('provide precisely the independent input coordinates')
        for out, op, args in self.steps:
            v = [a[q] for q in args]
            if op == 'zero': r = zero
            elif op == 'one': r = one
            elif op == 'copy': r = v[0]
            elif op == 'add': r = v[0] + v[1]
            elif op == 'sub': r = v[0] - v[1]
            elif op == 'mul': r = v[0] * v[1]
            elif op == 'inv': r = inverse(v[0])
            else: raise AssertionError(op)
            a[out] = reduce_value(r)
        return a

    def check(self, a, one=1, zero=0, reduce_value=lambda x: x):
        return all(reduce_value(sum((c * reduce(mul, (a[v] for v in mon), one)
                                     for c, mon in eq), zero)) == zero
                   for eq in self.equations())

    def audit_syntax(self):
        eqs = self.equations()
        occurrences = Counter()
        for eq in eqs:
            assert len(eq) <= 3
            assert all(c in [-1, 1] and len(m) <= 2 for c, m in eq)
            assert len({tuple(sorted(m)) for _, m in eq}) == len(eq)
            support = {v for _, m in eq for v in m}
            assert len(support) <= 3
            occurrences.update(support)
        assert max(occurrences.values(), default=0) <= 3
        assert len(self.variables) - len(eqs) == self.n + 3
        return {'variables': len(self.variables), 'equations': len(eqs),
                'max_degree': max(len(m) for eq in eqs for _, m in eq),
                'max_equation_support': max(len({v for _, m in eq for v in m}) for eq in eqs),
                'max_variable_occurrence': max(occurrences.values())}

    def constant_term(self):
        return sum(c for c, e in self.terms if not any(e))

    def local_base(self, p):
        # p is assumed prime. Use t=1 and integer x,z; P divisible by p,
        # or by 4 at p=2. For odd p, two squares represent every residue.
        if p == 2:
            z1, z2 = 1, 0
        else:
            target = -self.constant_term()**2 % p
            squares = {a*a % p: a for a in range(p)}
            z1, z2 = next((a, squares[(target-r) % p]) for r, a in squares.items()
                          if (target-r) % p in squares)
        return {**{x: 0 for x in self.inputs[:self.n]}, 'z1': z1, 'z2': z2, 't': 1}

    def local_solutions(self, p, k):
        """Finite modular checks; Hensel's lemma proves all-depth splitting.
        Return all roots mod p^k and corresponding integral assignments.
        """
        if k < 1:
            raise ValueError('k must be positive')
        base = self.local_base(p)
        P = 4*(self.constant_term()**2 + base['z1']**2 + base['z2']**2)
        D = 1+P*P
        roots = [0]
        mod = 1
        for _ in range(k):
            nxt = mod*p
            y = P*pow(D, -1, nxt) % nxt
            roots = [r+i*mod for r in roots for i in range(p)
                     if ((r+i*mod)**3-(r+i*mod)-y*y) % nxt == 0]
            mod = nxt
        ans = []
        for r in roots:
            a = self.evaluate({**base, 'u': r}, inverse=lambda x: pow(x, -1, mod),
                              reduce_value=lambda x: x % mod)
            assert self.check(a, reduce_value=lambda x: x % mod)
            ans.append(a)
        return ans


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON sparse integer polynomial')
    parser.add_argument('-o', '--output', help='output JSON (default stdout)')
    args = parser.parse_args()
    with open(args.input, encoding='utf-8') as f:
        c = Compiler(json.load(f))
    c.audit_syntax()
    s = json.dumps(c.result(), indent=2) + '\n'
    if args.output:
        with open(args.output, 'w', encoding='utf-8') as f:
            f.write(s)
    else:
        print(s, end='')

if __name__ == '__main__':
    main()
