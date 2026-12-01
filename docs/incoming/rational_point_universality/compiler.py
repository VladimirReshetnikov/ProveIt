#!/usr/bin/env python3
"""Exact symbolic reduction; no rational-point oracle. Requires SymPy.

The no-search complete-intersection variant has an extra G_m factor on
rational points. The single-hypersurface variant preserves them bijectively,
but exact critical-value elimination may be expensive.
"""
from dataclasses import dataclass
import sympy as sp


def intersective(z):
    return (z**3-z-1)*(z**2+23)


@dataclass
class Circuit:
    inputs: tuple
    gates: list  # ordered pairs (new symbol, expression of degree <= 2)
    equations: list

    @property
    def variables(self):
        return self.inputs + tuple(v for v, _ in self.gates)

    def evaluate(self, values):
        env = dict(zip(self.inputs, values, strict=True))
        for v, expr in self.gates:
            env[v] = sp.expand(expr.subs(env, simultaneous=True))
        return env


def normalize(polynomials, variables):
    """Return ordered quadratic graph equations and final output=0 equations."""
    variables = tuple(variables)
    gates, out_eqs = [], []
    counter = 0
    used = set(variables)

    def gate(expr):
        nonlocal counter
        while True:
            v = sp.Symbol(f'gate_{counter}')
            counter += 1
            if v not in used:
                break
        used.add(v)
        gates.append((v, expr))
        return v

    def compile_expr(expr):
        if expr.is_Integer or expr in variables:
            return expr
        if expr.is_Add or expr.is_Mul:
            args = list(expr.args)
            a = compile_expr(args[0])
            for t in args[1:]:
                b = compile_expr(t)
                a = gate(a+b if expr.is_Add else a*b)
            return a
        if expr.is_Pow and expr.exp.is_Integer and expr.exp >= 0:
            n = int(expr.exp)
            if n == 0:
                return sp.Integer(1)
            a = compile_expr(expr.base)
            # binary powering, without expanding the original input
            result = sp.Integer(1)
            while n:
                if n & 1:
                    result = gate(result*a)
                n >>= 1
                if n:
                    a = gate(a*a)
            return result
        raise ValueError(f'Unsupported polynomial expression: {expr}')

    for f in polynomials:
        f = sp.sympify(f)
        if f.free_symbols - set(variables):
            raise ValueError('Undeclared input variable')
        if f == 0:
            continue
        out_eqs.append(compile_expr(f))
    eqs = [v-e for v,e in gates] + out_eqs
    return Circuit(variables, gates, eqs)


def selector_system(polynomials, variables):
    """Force z=0 at rational points; a root of g yields fixed local witnesses."""
    variables = tuple(variables)
    z = sp.Dummy('selector')
    w = sp.Dummy('dummy')
    g = intersective(z)
    equations = [g*sp.sympify(f) for f in polynomials] + [z*g, w]
    return normalize(equations, variables+(z,w))


def squared_sum(circuit):
    return sp.expand(sum(q*q for q in circuit.equations))


def critical_eliminant(P, variables):
    """A nonzero Q[T] polynomial vanishing at all complex critical values.

    Existence follows from constancy of P on each irreducible component of
    its gradient-zero locus. Lexicographic elimination is exact.
    """
    variables = tuple(variables)
    T = sp.Dummy('critical_value')
    P = sp.sympify(P)
    ideal = [sp.diff(P,z) for z in variables] + [T-P]
    G = sp.groebner(ideal, *variables, T, order='lex', domain=sp.QQ)
    candidates = [sp.Poly(g, T, domain=sp.QQ) for g in G
                  if g != 0 and g.free_symbols <= {T}]
    if not candidates:
        raise ArithmeticError('Missing critical eliminant (unexpected)')
    return min(candidates, key=lambda p:p.degree())


def choose_lambda(P, variables):
    G = critical_eliminant(P, variables)
    T = G.gen
    lam = 1
    while True:
        B = sp.Poly(27*lam**4*T**4+4, T, domain=sp.QQ)
        if sp.gcd(G,B).degree() == 0:
            return lam, G
        lam += 1


def hypersurface(P, variables):
    """Return (u, lambda, eliminant, polynomial H); degree <=8 if deg P<=4."""
    u = sp.Dummy('u')
    lam, G = choose_lambda(P, variables)
    return u, lam, G, u**3+u-lam**2*P**2


def compile_hypersurface(polynomials, variables):
    circuit = selector_system(polynomials, variables)
    P = squared_sum(circuit)
    return circuit, hypersurface(P, circuit.variables)


def explicit_quadrics(circuit):
    """No elimination: use invertible scaling s, and graph equations.

    Rational points are X(Q) x Q^*, not bijective with X(Q). All local
    witnesses use s=1. Degrees <=2 and geometric smoothness are proved
    in the paper, not inferred from a finite computation.
    """
    s, b, u, t, h, v = [sp.Dummy(n) for n in ('s','b','u','t','h','v')]
    r = tuple(sp.Dummy(f'r{i}') for i in range(len(circuit.equations)))
    eqs = [ri-q for ri,q in zip(r,circuit.equations)]
    eqs += [t-sum(ri**2 for ri in r), h-s*t, v-u*u,
            u*v+u-h*h, s*b-1]
    return (circuit.variables+(s,b,u,t,h,v)+r, eqs, (s,b,u,t,h,v,r))


def local_selector_mod_p(p):
    """Return a simple root mod odd p; p=2 handled by the square criterion."""
    if p == 2:
        raise ValueError('Use -23 = 1 mod 8 for p=2')
    # Select one factor, not necessarily a simple root of their product.
    for z in range(p):
        if (z**3-z-1)%p == 0 and (3*z*z-1)%p != 0:
            return z, 3
        if (z*z+23)%p == 0 and (2*z)%p != 0:
            return z, 2
    raise ArithmeticError(f'No simple factor root at p={p}')


def local_factor_lift(p, k):
    """A root of g modulo p^k, using digit lifting (finite test only)."""
    if k < 1:
        raise ValueError('k must be >=1')
    if p == 2:
        # A square root of -23 exists in Z_2. For finite checks only,
        # search directly for one residue modulo the requested power.
        return next(z for z in range(2**k) if (z*z+23)%(2**k)==0)
    z, d = local_selector_mod_p(p)
    f = (lambda x:x**3-x-1) if d==3 else (lambda x:x*x+23)
    mod = p
    for _ in range(1,k):
        z = next(z+j*mod for j in range(p) if f(z+j*mod)%(mod*p)==0)
        mod *= p
    return z
