#!/usr/bin/env python3
"""Exact compiler for the elliptic lifting theorem. Requires SymPy.

Input JSON: {"nvars": n, "polynomials": [[[coefficient, [e1,...,en]], ...], ...]}.
Each polynomial is a list of nonzero (or zero) integer-coefficient monomials.
The program makes a degree-eight hypersurface and a quadratic presentation.
All ideal calculations are over QQ; the search halts by Proposition 4.3.
"""
import argparse
import json
from pathlib import Path
import sympy as S


def encode(poly, variables):
    """Sparse exact representation, with a deterministic variable order."""
    return [[int(c), list(m)] for m, c in S.Poly(poly, *variables, domain=S.ZZ).terms() if c]


def read_input(data):
    n = data['nvars']
    if type(n) is not int or n < 1:
        raise ValueError('nvars must be a positive integer')
    polynomials = data['polynomials']
    if not isinstance(polynomials, list):
        raise ValueError('polynomials must be a list')
    for terms in polynomials:
        if not isinstance(terms, list):
            raise ValueError('each polynomial must be a list of terms')
        for term in terms:
            c, e = term
            if type(c) is not int or len(e) != n or any(type(k) is not int or k < 0 for k in e):
                raise ValueError('expected integer coefficient and n nonnegative exponents')
    return n, polynomials


def quadratic_gates(n, polynomials):
    u = list(S.symbols(f'u0:{n}'))
    gates = []
    q = []

    def gate(expr):
        g = S.Symbol(f'g{len(gates)}')
        gates.append((g, expr))
        q.append(g-expr)
        return g

    def power(a, e):
        if e == 0:
            return S.Integer(1)
        if e == 1:
            return a
        h = power(a, e//2)
        sq = gate(h*h)
        return gate(sq*a) if e % 2 else sq

    def monomial(c, es):
        a = S.Integer(abs(c))
        for v, e in zip(u, es):
            if e:
                b = power(v, e)
                a = gate(a*b)
        return a

    def total(terms):
        a = S.Integer(0)
        for b in terms:
            a = gate(a+b)
        return a

    for terms in polynomials:
        positive, negative = [], []
        for c, es in terms:
            if c:
                (positive if c > 0 else negative).append(monomial(c, es))
        q.append(total(positive)-total(negative))
    return u, gates, q


def smooth_scale(A, w, *, start=1):
    """Test critical values of A; extra critical coordinates t,z must be zero."""
    if type(start) is not int or start < 1:
        raise ValueError('start must be positive')
    grad = [S.diff(A,v) for v in w]
    c = start
    tested = []
    while True:
        g = S.groebner(grad + [27*c**4*A**4+4], *w, domain=S.QQ, order='grevlex')
        unit = len(g.polys) == 1 and g.polys[0].as_expr() == 1
        tested.append({'c':c, 'unit_ideal':bool(unit)})
        if unit:
            return c, tested
        c += 1


def build_from_quadratics(w, q):
    t, x = S.symbols('t x')
    z = list(S.symbols('z0:4'))
    A = sum((a*a for a in q), S.Integer(0))
    F = A+t**4+sum(v*v for v in z)
    c, tested = smooth_scale(A,w)
    H = x**3+x-c*c*F*F
    hv = [x]+list(w)+[t]+z
    a = list(S.symbols(f'a0:{len(q)}'))
    T, b, d = S.symbols('T b d')
    quadrics = [v-r for v,r in zip(a,q)] + [T-t*t, b-sum(v*v for v in a)-T*T-sum(v*v for v in z),d-x*x,x*d+x-c*c*b*b]
    qv = hv+a+[T,b,d]
    assert S.Poly(H,*hv).total_degree()==8
    assert all(S.Poly(r,*qv).total_degree()<=2 for r in quadrics)
    # Symbolic graph elimination check by direct substitution.
    subs = {**dict(zip(a,q)),T:t*t,b:F,d:x*x}
    assert all(S.expand(r.subs(subs,simultaneous=True))==0 for r in quadrics[:-1])
    assert S.expand(quadrics[-1].subs(subs,simultaneous=True)-H)==0
    return {'w':w,'q':q,'x':x,'t':t,'z':z,'A':A,'F':F,'c':c,'tested':tested,
            'H':H,'hv':hv,'quadrics':quadrics,'qv':qv}


def compile_system(data):
    n, polys=read_input(data)
    u, gates, q=quadratic_gates(n,polys)
    b=build_from_quadratics(u+[g for g,_ in gates],q)
    result={
        'original_variables':[str(v) for v in u],
        'gate_variables':[str(v) for v,_ in gates],
        'gate_definitions':[{'name':str(g),'expression':str(expr)} for g,expr in gates],
        'quadratic_normal_form': [encode(r,b['w']) for r in q],
        'quadratic_normal_form_variables':[str(v) for v in b['w']],
        'c':b['c'],'smoothness_search':b['tested'],
        'hypersurface':{'variables':[str(v) for v in b['hv']], 'polynomial':encode(b['H'],b['hv']), 'degree':8},
        'complete_intersection':{'variables':[str(v) for v in b['qv']], 'polynomials':[encode(r,b['qv']) for r in b['quadrics']]},
    }
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    data=json.loads(args.input.read_text())
    result=compile_system(data)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(f"c={result['c']}; degree 8; variables={len(result['hypersurface']['variables'])}; "
          f"tested={len(result['smoothness_search'])}; output={args.output}")

if __name__=='__main__':
    main()
