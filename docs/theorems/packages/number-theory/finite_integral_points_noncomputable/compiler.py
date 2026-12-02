#!/usr/bin/env python3
"""Compile P(a,x) to the smooth two-equation envelope in paper.tex.

Requires Python 3 and SymPy. The compiler works with any integer polynomial;
it does not generate the upstream universal single-fold polynomial.
"""
from dataclasses import dataclass
from itertools import product
from math import isqrt, prod
from pathlib import Path
import json
import sympy as s


@dataclass
class Envelope:
    a: s.Symbol
    x: tuple
    u: tuple
    gates: list
    gate_exprs: list
    z: s.Symbol
    b: s.Symbol
    v: tuple
    t: s.Symbol
    w: s.Symbol
    residuals: list
    E1: s.Expr
    E2: s.Expr

    @property
    def variables(self):
        return (*self.x, *(v for block in self.u for v in block), *self.gates,
                self.z, self.b, *self.v, self.t, self.w)

    def circuit_values(self, xvalues, aval):
        d = dict(zip(self.x, xvalues, strict=True))
        d[self.a] = aval
        for c, rhs in zip(self.gates, self.gate_exprs):
            d[c] = rhs.subs(d, simultaneous=True)
        return d

    def section(self, denominator, aval=None):
        assert denominator in (2, 3)
        d = self.circuit_values([0]*len(self.x), self.a if aval is None else aval)
        d.update({u: 0 for block in self.u for u in block})
        d.update({self.z: s.Rational(1, denominator), self.b: 0,
                  self.t: 0, self.w: -1, **{v: 0 for v in self.v}})
        return d

    def integral_lift(self, n, reps):
        assert len(reps) == len(self.x)
        assert all(len(rep) == 4 and all(isinstance(i, int) for i in rep) for rep in reps)
        xs = [sum(i*i for i in rep) for rep in reps]
        d = self.circuit_values(xs, n)
        if d[self.gates[-1]] != 0:
            raise ValueError('Projected tuple is not a zero of P')
        for block, rep in zip(self.u, reps):
            d.update(zip(block, rep))
        d.update({self.z: 0, self.b: 1, self.t: 0, self.w: -1,
                  **{v: 0 for v in self.v}})
        return d


def compile_envelope(P, a, x):
    """Return E1,E2 plus all metadata, preserving gate choices uniquely."""
    x = tuple(x)
    if not x or len(set((a, *x))) != len(x)+1 or not all(isinstance(y, s.Symbol) for y in (a,*x)):
        raise ValueError('Distinct symbolic input a and nonempty witness tuple required')
    P = s.Poly(P, a, *x, domain=s.ZZ).as_expr()
    taken = {str(y) for y in (a, *x)}

    def fresh(name):
        while name in taken:
            name = '_' + name
        taken.add(name)
        return s.Symbol(name)

    gates, exprs, q = [], [], []

    def gate(expr):
        c = fresh(f'c{len(gates)+1}')
        gates.append(c)
        exprs.append(s.sympify(expr))
        q.append(c-expr)
        return c

    def build(expr):
        if expr.is_Integer or expr.is_Symbol:
            return expr
        if expr.is_Add or expr.is_Mul:
            args = [build(arg) for arg in expr.args]
            acc = args[0]
            for nxt in args[1:]:
                acc = gate(acc+nxt if expr.is_Add else acc*nxt)
            return acc
        if expr.is_Pow and expr.exp.is_Integer and expr.exp >= 0:
            n = int(expr.exp)
            if n == 0:
                return s.Integer(1)
            base = build(expr.base)
            acc = base
            for _ in range(n-1):
                acc = gate(acc*base)
            return acc
        raise ValueError(f'Unsupported expression: {expr}')

    out = gate(build(P))  # output copy also handles zero, constant, or input P
    u = tuple(tuple(fresh(f'u{i+1}_{j+1}') for j in range(4)) for i in range(len(x)))
    q.extend(xi - sum(y*y for y in block) for xi, block in zip(x,u))
    z, b = fresh('z'), fresh('b')
    q.extend([b-(2*z-1)*(3*z-1), b*z, b*out])
    v = tuple(fresh(f'v{j+1}') for j in range(4))
    t,w = fresh('t'),fresh('w')
    E1 = sum(y*y for y in q) + sum(y*y for y in v) + t*(2*t-1)
    E2 = (4*t-1)*w-1
    return Envelope(a,x,u,gates,exprs,z,b,v,t,w,q,E1,E2)


def r4_formula(n):
    if n == 0:
        return 1
    if n < 0:
        return 0
    return 8*sum(d for d in range(1,n+1) if n%d == 0 and d%4 != 0)


def r4_bruteforce(n):
    return sum(sum(x*x for x in v) == n for v in product(range(-isqrt(n), isqrt(n)+1), repeat=4))


def check():
    a,h,k = s.symbols('a h k')
    P=(h-2*a-1)**2+(2*k-a)**2
    X=compile_envelope(P,a,(h,k))
    variables=(a,*X.variables)
    assert all(s.Poly(q,*variables).total_degree() <= 2 for q in X.residuals)
    degrees = [s.Poly(E,*variables).total_degree() for E in (X.E1,X.E2)]
    assert degrees == [4,2]
    assert len(X.variables) == 5*len(X.x)+len(X.gates)+8
    D=s.Matrix([X.E1,X.E2]).jacobian([X.t,X.w]).det()
    assert s.expand(D-(4*X.t-1)**2)==0
    # Inverse for determinant modulo E2: D*w^2-1 = E2*(E2+2).
    assert s.expand(D*X.w**2-1-X.E2*(X.E2+2))==0
    for d in (2,3):
        section=X.section(d)
        assert all(s.expand(E.subs(section, simultaneous=True))==0 for E in (X.E1,X.E2))
    # In characteristic 2, t and w can be eliminated with unit coefficients.
    E1_no_t = X.E1 - X.t*(2*X.t-1)
    assert s.Poly(X.E1-E1_no_t+X.t,*variables,modulus=2).is_zero
    assert s.Poly(X.E2+X.w+1,*variables,modulus=2).is_zero
    # Circuit works over all integer inputs, not just at zeros.
    for av,hv,kv in product(range(-2,3), repeat=3):
        ds=X.circuit_values([hv,kv],av)
        assert ds[X.gates[-1]] == P.subs({a:av,h:hv,k:kv})
    for n in range(31):
        assert r4_bruteforce(n)==r4_formula(n), n
    examples=[]
    for n in range(9):
        # Analytic classification for this toy polynomial (not a finite search for negatives).
        solution=(2*n+1,n//2) if n%2==0 else None
        count=prod(r4_formula(x) for x in solution) if solution else 0
        if solution:
            reps=[next(t for t in product(range(-isqrt(v),isqrt(v)+1),repeat=4) if sum(j*j for j in t)==v) for v in solution]
            lifted=X.integral_lift(n,reps)
            assert all(s.expand(E.subs(lifted,simultaneous=True))==0 for E in (X.E1,X.E2))
        examples.append({'parameter':n,'natural_solution':solution,'integral_point_count':count})
    assert [examples[n]['integral_point_count'] for n in (0,2,4)]==[8,384,2496]
    report={'input_polynomial':str(P),'parameter':str(a),'witness_coordinates':[str(v) for v in X.x],
            'ambient_relative_dimension':len(X.variables),'fiber_dimension':len(X.variables)-2,
            'degrees_including_parameter':degrees,'jacobian_minor':str(s.factor(D)),
            'coordinates':[str(v) for v in X.variables],
            'gate_equations':[str(c-e) for c,e in zip(X.gates,X.gate_exprs)],
            'residuals':[str(q) for q in X.residuals], 'equations':[str(X.E1),str(X.E2)],
            'local_section_formulas':{str(d):{str(k):str(v) for k,v in X.section(d).items()} for d in (2,3)},
            'examples':examples,'checks':'passed: degrees, Jacobian inverse, both sections, characteristic two, circuit values, four-square counts, example lifts'}
    Path(__file__).with_name('toy_instance.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report['checks'])
    for e in examples:
        print(e)
    print('Toy instance written to toy_instance.json.')


if __name__ == '__main__':
    check()
