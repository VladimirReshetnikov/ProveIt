#!/usr/bin/env python3
"""Exact arithmetic-circuit compiler for the spectral transfer theorem.

Input JSON has `variables` (first two are u=n-1 and j; the rest are
witnesses) and `terms`: a list of [integer coefficient, exponent list].
The input polynomial must already be specialized at the program parameter
and shifted n -> u+1. The compiler does not decide single-foldness.
All residuals and energies are evaluated over the nonnegative integers.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
from collections import Counter


class Compiler:
    def __init__(self, variables, terms):
        if len(variables) < 2 or variables[:2] != ['u', 'j']:
            raise ValueError('first two variables must be u, j')
        if len(set(variables)) != len(variables) or any(v in ('s','t') or v.startswith('gate_') for v in variables):
            raise ValueError('duplicate or reserved variable name')
        self.variables = list(variables)
        self.gates = []
        positive, negative = [], []
        for coefficient, exponents in terms:
            if not isinstance(coefficient, int) or len(exponents) != len(variables) or any(not isinstance(k, int) or k < 0 for k in exponents):
                raise ValueError('invalid monomial')
            if not coefficient:
                continue
            v = self.new_gate('constant', abs(coefficient))
            for name, k in zip(variables, exponents):
                for _ in range(k):
                    v = self.new_gate('multiply', v, name)
            (positive if coefficient > 0 else negative).append(v)
        self.plus = self.sum_gates(positive)
        self.minus = self.sum_gates(negative)
        self.names = ['s', 't'] + self.variables + [g[0] for g in self.gates]

    def new_gate(self, op, *args):
        v = f'gate_{len(self.gates)}'
        self.gates.append((v, op, *args))
        return v

    def sum_gates(self, names):
        if not names:
            return self.new_gate('constant', 0)
        acc = names[0]
        for v in names[1:]:
            acc = self.new_gate('add', acc, v)
        return acc

    def canonical(self, inputs, s=1, t=0):
        if len(inputs) != len(self.variables):
            raise ValueError('wrong input length')
        x = dict(zip(self.variables, inputs))
        x.update(s=s, t=t)
        for v, op, *args in self.gates:
            x[v] = self.gate_value(x, op, args)
        return tuple(x[v] for v in self.names)

    @staticmethod
    def gate_value(x, op, args):
        if op == 'constant':
            return args[0] * x['s']
        a, b = map(x.__getitem__, args)
        if op == 'multiply':
            return a*b
        if op == 'add':
            return a+b
        raise ValueError(op)

    def residuals(self, vec):
        if len(vec) != len(self.names) or any(not isinstance(k, int) or k < 0 for k in vec):
            raise ValueError('expected nonnegative integer occupations')
        x = dict(zip(self.names, vec))
        s, t = x['s'], x['t']
        r = [s*(s-1), t*(t-1), s*t]
        r.extend((1-s)*x[v] for v in self.names[2:])
        r.extend(x[v]-self.gate_value(x,op,args) for v,op,*args in self.gates)
        r.append(x[self.plus]-x[self.minus])
        return r

    def evaluate(self, vec):
        q = sum(r*r for r in self.residuals(vec))
        s, t, u = vec[:3]
        return q, u+2*s+t+2*(1+sum(vec))*q

    def invalid_counts(self, E):
        c = Counter()
        if E < 2:
            return c
        for v in tuples_at_most(E//2-1, len(self.names)):
            q,h = self.evaluate(v)
            if q and h <= E:
                c[h] += 1
        return c

    def describe(self):
        return dict(variables=self.names, gates=self.gates,
                    output_equality=[self.plus,self.minus],
                    selector_residuals=['s*(s-1)','t*(t-1)','s*t'],
                    activation_residuals=[f'(1-s)*{v}' for v in self.names[2:]],
                    gate_residual_convention='v-c*s, v-x-y, or v-x*y',
                    energy='u+2*s+t+2*(1+sum(occupations))*sum(residual^2)',
                    number_operator_degree_bound=5, locality_bound=4)


def tuples_at_most(total, d):
    if d == 0:
        yield ()
        return
    for j in range(total+1):
        for tail in tuples_at_most(total-j, d-1):
            yield (j,)+tail


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    spec = json.loads(args.input.read_text())
    compiler = Compiler(spec['variables'], spec['terms'])
    args.output.write_text(json.dumps(compiler.describe(), indent=2)+'\n')


if __name__ == '__main__':
    main()
