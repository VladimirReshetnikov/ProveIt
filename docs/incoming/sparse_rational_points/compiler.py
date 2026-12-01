#!/usr/bin/env python3
"""Exact sparse quadratic compiler for the construction in paper.tex.

Input: JSON {'n': n, 'terms': [{'coefficient': c, 'exponents': [e1,...,en]}, ...]}.
Output: JSON equation list; all variables are rational unknowns.
Each equation is a list of [coefficient, list_of_variables] monomials.
The gate metadata supplies an explicit graph evaluator, not a solver.
No third-party dependencies.
"""
import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path


def normalize(spec):
    n = spec['n']
    if type(n) is not int or n < 0:
        raise ValueError('n must be a nonnegative integer')
    terms = defaultdict(int)
    for term in spec['terms']:
        c, e = term['coefficient'], tuple(term['exponents'])
        if type(c) is not int or len(e) != n or any(type(i) is not int or i < 0 for i in e):
            raise ValueError('invalid polynomial term')
        terms[e] += c
    return {'n': n, 'terms': [{'coefficient': c, 'exponents': list(e)}
                             for e, c in sorted(terms.items()) if c]}


def eval_poly(spec, x):
    result = Fraction(0)
    for term in spec['terms']:
        value = Fraction(term['coefficient'])
        for a, e in zip(x, term['exponents']):
            value *= Fraction(a)**e
        result += value
    return result


class Circuit:
    def __init__(self):
        self.gates = []
        self.constants = {}

    def gate(self, op, *args):
        w = 'g' + str(len(self.gates) + 1)
        self.gates.append({'op': op, 'out': w, 'args': list(args)})
        return w

    def const(self, c):
        if c in self.constants:
            return self.constants[c]
        if c == 0:
            w = self.gate('zero')
        elif c == 1:
            w = self.gate('one')
        elif c < 0:
            w = self.gate('sub', self.const(0), self.const(-c))
        else:
            w = self.const(1)
            for bit in bin(c)[3:]:
                w = self.gate('add', w, w)
                if bit == '1':
                    w = self.gate('add', w, self.const(1))
        self.constants[c] = w
        return w

    def power(self, x, e):
        if e == 0:
            return self.const(1)
        w = x
        for bit in bin(e)[3:]:
            w = self.gate('mul', w, w)
            if bit == '1':
                w = self.gate('mul', w, x)
        return w

    def polynomial(self, spec, x):
        w = self.const(0)
        for term in spec['terms']:
            c = self.const(term['coefficient'])
            for a, e in zip(x, term['exponents']):
                if e:
                    c = self.gate('mul', c, self.power(a, e))
            w = self.gate('add', w, c)
        return w

    def mul(self, *args):
        w, *rest = args
        for a in rest:
            w = self.gate('mul', w, a)
        return w

    def add(self, *args):
        w, *rest = args
        for a in rest:
            w = self.gate('add', w, a)
        return w

    def sub(self, a, b):
        return self.gate('sub', a, b)


def equation_terms(gate):
    op, args = gate['op'], gate['args']
    if op == 'assert_zero':
        return [[1, [args[0]]]]
    w = gate['out']
    terms = [[1, [w]]]
    if op == 'zero':
        return terms
    if op == 'one':
        return terms + [[-1, []]]
    if op == 'copy':
        return terms + [[-1, [args[0]]]]
    if op == 'mul':
        return terms + [[-1, args]]
    if op in ('add', 'sub'):
        return terms + [[-1, [args[0]]], [-1 if op == 'add' else 1, [args[1]]]]
    raise ValueError(op)


def sparsify(base, gates, outputs):
    # One separate leaf per operand occurrence, including repeated operands.
    terminal = [{'op': 'assert_zero', 'args': [v]} for v in outputs]
    raw = gates + terminal
    uses = Counter(v for g in raw for v in g['args'])
    serial = 0
    trees, leaves = {}, {}

    def newcopy(parent, definitions):
        nonlocal serial
        serial += 1
        w = 'c' + str(serial)
        definitions.append({'op': 'copy', 'out': w, 'args': [parent]})
        return w

    def make_tree(v, count, definitions):
        if count == 0:
            return []
        if count == 1:
            return [newcopy(v, definitions)]
        a, b = newcopy(v, definitions), newcopy(v, definitions)
        # The newly introduced children themselves serve as leaves when possible.
        left, right = count // 2, count - count // 2
        return (([a] if left == 1 else make_tree(a, left, definitions)) +
                ([b] if right == 1 else make_tree(b, right, definitions)))

    for v in base + [g['out'] for g in gates]:
        definitions = []
        leaves[v] = iter(make_tree(v, uses[v], definitions))
        trees[v] = definitions
    result = []
    for v in base:
        result.extend(trees[v])
    for g in raw:
        new = dict(g, args=[next(leaves[v]) for v in g['args']])
        result.append(new)
        if 'out' in new:
            result.extend(trees[new['out']])
    for g in result:
        g['terms'] = equation_terms(g)
    return result


def compile_polynomial(spec):
    spec = normalize(spec)
    x = ['x' + str(i+1) for i in range(spec['n'])]
    base = x + ['z', 'a', 'b', 'X', 'u']
    c = Circuit()
    f = c.polynomial(spec, x)
    P = c.add(c.mul(f, f), c.mul('z', 'z'))
    t = c.add('a', 'b')
    d = c.add(c.sub(c.mul(c.const(3), 'a', 'a'), c.const(1)), c.mul(c.const(2), 'b'))
    D = c.mul(c.sub('a', c.const(1)), t, d, c.sub(c.mul('X', 'X'), c.const(1)))
    F1 = c.add(c.sub(c.mul('b', 'b'), c.mul('a', 'a', 'a')), 'a')
    F2 = c.sub(c.sub(c.mul('X', 'X', 'X'), 'X'), c.mul(t, t, P, P))
    F3 = c.sub(c.mul('u', D), c.const(1))
    equations = sparsify(base, c.gates, [F1, F2, F3])
    variables = base + [g['out'] for g in equations if 'out' in g]
    return {'source': spec, 'projection_variables': x, 'base_variables': base,
            'variables': variables, 'dimension': spec['n']+2, 'equations': equations}


def eval_equation(gate, values):
    result = Fraction(0)
    for coefficient, monomial in gate['terms']:
        v = Fraction(coefficient)
        for a in monomial:
            v *= values[a]
        result += v
    return result


def extend_graph(compiled, base_values, require_zero=True):
    values = {v: Fraction(base_values[v]) for v in compiled['base_variables']}
    for g in compiled['equations']:
        op = g['op']
        a = [values[v] for v in g['args']]
        if op == 'assert_zero':
            if require_zero and a[0] != 0:
                raise ValueError(f'nonzero terminal residual {a[0]}')
            continue
        if op == 'zero': value = Fraction(0)
        elif op == 'one': value = Fraction(1)
        elif op == 'copy': value = a[0]
        elif op == 'add': value = a[0]+a[1]
        elif op == 'sub': value = a[0]-a[1]
        elif op == 'mul': value = a[0]*a[1]
        else: raise ValueError(op)
        values[g['out']] = value
        assert eval_equation(g, values) == 0
    return values


def rational_lift(compiled, x):
    if len(x) != compiled['source']['n'] or eval_poly(compiled['source'], x) != 0:
        raise ValueError('x is not a rational zero of the original polynomial')
    v = dict(zip(compiled['projection_variables'], x))
    v.update(z=0, a=-1, b=0, X=0, u=Fraction(-1,4))
    return extend_graph(compiled, v)


def audit_syntax(compiled):
    occurrences = Counter()
    variables = set(compiled['variables'])
    assert len(variables) == len(compiled['variables'])
    for g in compiled['equations']:
        terms = g['terms']
        assert 1 <= len(terms) <= 3
        monomials = set()
        here = set()
        for c, m in terms:
            assert c in (-1, 1)
            assert len(m) <= 2 and len(set(m)) == len(m)
            assert set(m) <= variables
            assert tuple(sorted(m)) not in monomials
            monomials.add(tuple(sorted(m)))
            here.update(m)
        assert len(here) <= 3
        occurrences.update(here)
    assert max(occurrences.values(), default=0) <= 3
    assert len(compiled['variables'])-len(compiled['equations']) == compiled['dimension']
    return {'variables': len(variables), 'equations': len(compiled['equations']),
            'max_occurrences': max(occurrences.values(), default=0)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    compiled = compile_polynomial(json.loads(args.input.read_text()))
    print(audit_syntax(compiled))
    args.output.write_text(json.dumps(compiled, indent=2)+'\n')


if __name__ == '__main__':
    main()
