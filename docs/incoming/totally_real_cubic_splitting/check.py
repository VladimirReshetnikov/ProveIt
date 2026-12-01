#!/usr/bin/env python3
"""Exact finite sanity checks (not proofs of the universal theorem)."""
from fractions import Fraction as Q
from sympy import QQ, sqrt, Symbol, CRootOf
from compiler import Compiler
import json
from pathlib import Path

examples = [
    ('zero', {'n': 1, 'terms': []}, [Q(0)]),
    ('one', {'n': 0, 'terms': [[1, []]]}, None),
    ('x2_plus_1', {'n': 1, 'terms': [[1, [2]], [1, [0]]]}, None),
    ('x_minus_2', {'n': 1, 'terms': [[1, [1]], [-2, [0]]]}, [Q(2)]),
    ('two_vars', {'n': 2, 'terms': [[3, [2, 1]], [-7, [1, 0]], [4, [0, 0]]]}, [Q(1), Q(1)]),
    ('negative_coeff', {'n': 1, 'terms': [[-257, [13]], [257, [0]]]}, [Q(1)]),
]
K2 = QQ.algebraic_field(sqrt(15))
x = Symbol('x')
K3 = QQ.algebraic_field(CRootOf(4*x**3-4*x-1, 0))
primes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
checks = 0
for name, spec, rational_root in examples:
    c = Compiler(spec)
    counts = c.audit_syntax()
    print(name, counts)
    if rational_root is not None:
        for u in [-1,0,1]:
            a = c.evaluate({**dict(zip(c.inputs, rational_root)), 'z1':Q(0),'z2':Q(0),'t':Q(1),'u':Q(u)}, one=Q(1), zero=Q(0))
            assert a[c.f] == 0 and a[c.y] == 0 and c.check(a, one=Q(1), zero=Q(0))
            checks += 1
    P0 = 4*(c.constant_term()**2+1)
    for K, v, u in [(K2, K2.unit/K2.convert(5), -K2.one/K2.convert(4)), (K3,K3.one,K3.unit)]:
        a = c.evaluate({**{v:K.zero for v in c.inputs[:c.n]}, 'z1':K.one,'z2':K.zero,'t':v/K.convert(P0),'u':u}, one=K.one,zero=K.zero)
        assert a[c.v] == v and c.check(a,one=K.one,zero=K.zero)
        checks += 1
    for p in primes:
        for k in range(1,5):
            sol = c.local_solutions(p,k)
            if p != 2 or k >= 2:
                assert len(sol) >= 3
            else:
                assert len(sol) >= 2
            checks += len(sol)
    if name == 'x2_plus_1':
        Path('example_input.json').write_text(json.dumps(spec,indent=2)+'\n')
        Path('example_compiled.json').write_text(json.dumps(c.result(),indent=2)+'\n')
print('PASS:', checks, 'exact rational, number-field or modular assignments; all syntax audits passed.')
