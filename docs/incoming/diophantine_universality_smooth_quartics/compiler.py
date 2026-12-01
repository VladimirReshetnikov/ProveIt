"""Exact symbolic implementation of the quartic Diophantine compiler.

Given an *explicit* input polynomial P(A,w), builds an acyclic gate system,
then the quartic in the paper. No single-fold universal polynomial is bundled.
Requires SymPy. The geometric proof is in paper.tex, not in this program.
"""
from dataclasses import dataclass
from itertools import count
import sympy as sp


@dataclass
class GateSystem:
    A: sp.Symbol
    h: sp.Symbol
    raw: tuple
    wires: tuple
    gates: list
    residuals: tuple
    outputs: tuple
    decoded: tuple

    def evaluate(self, a, raw_values):
        """Evaluate the unique gate lift at h=1 (whether or not P=0)."""
        if len(raw_values) != len(self.raw):
            raise ValueError("Wrong number of raw inputs")
        env = dict(zip(self.raw, map(int, raw_values)))
        for dest, kind, args in self.gates:
            if kind == 'parameter':
                env[dest] = int(a)
            elif kind == 'constant':
                env[dest] = args[0]
            elif kind == 'add':
                env[dest] = env[args[0]] + env[args[1]]
            elif kind == 'mul':
                env[dest] = env[args[0]] * env[args[1]]
            else:
                raise AssertionError(kind)
        return env

    def decoded_tuple(self, env):
        return tuple(env[v] for v in self.decoded)

    def accepts(self, env):
        l, r = self.outputs
        return env[l] == env[r]


def compile_polynomial(P, A, witness_symbols, integer_lift=False):
    """Compile P=0 with h=1. In integer_lift mode replace each original
    witness by a sum of four squares of signed raw inputs.
    All generated symbol names are independent of the input symbol names.
    """
    original = tuple(witness_symbols)
    poly = sp.Poly(P, A, *original, domain=sp.ZZ)
    a, h = sp.symbols('A h')
    if integer_lift:
        raw = tuple(sp.Symbol(f'y{j}_{k}') for j in range(len(original)) for k in range(4))
    else:
        raw = tuple(sp.Symbol(f'w{j}') for j in range(len(original)))
    wires = list(raw)
    gates, residuals = [], []
    seq = count()
    const_cache = {}

    def gate(kind, *args):
        z = sp.Symbol(f'g{next(seq)}')
        gates.append((z, kind, args))
        wires.append(z)
        if kind == 'parameter':
            q = z-a*h
        elif kind == 'constant':
            q = z-args[0]*h
        elif kind == 'add':
            q = z-args[0]-args[1]
        elif kind == 'mul':
            q = h*z-args[0]*args[1]
        else:
            raise ValueError(kind)
        residuals.append(q)
        return z

    def constant(n):
        if n not in const_cache:
            const_cache[n] = gate('constant', int(n))
        return const_cache[n]

    def add_many(items):
        items = list(items)
        if not items:
            return constant(0)
        z = items[0]
        for x in items[1:]:
            z = gate('add', z, x)
        return z

    param = gate('parameter')
    if integer_lift:
        decoded = tuple(add_many(gate('mul', x, x) for x in raw[4*j:4*j+4])
                        for j in range(len(original)))
    else:
        decoded = raw
    inputs = (param, *decoded)
    pos, neg = [], []
    for exponents, coeff in poly.terms():
        if coeff == 0:
            continue
        factors = [x for x, e in zip(inputs, exponents) for _ in range(e)]
        c = abs(int(coeff))
        if c != 1 or not factors:
            factors.insert(0, constant(c))
        z = factors[0]
        for x in factors[1:]:
            z = gate('mul', z, x)
        (pos if coeff > 0 else neg).append(z)
    lp, rp = add_many(pos), add_many(neg)
    residuals.append(lp-rp)
    return GateSystem(a, h, raw, tuple(wires), gates, tuple(residuals), (lp, rp), decoded)


@dataclass
class Quartic:
    A: sp.Symbol
    t: sp.Symbol
    x: tuple
    u: tuple
    v: sp.Symbol
    H: sp.Expr

    def polynomial(self, b):
        if int(b) != b or b < 2:
            raise ValueError('b must be an integer >=2')
        return sp.expand(self.H + sum(z*z for z in self.u) + b*self.v**2-self.v)

    @property
    def critical_variables(self):
        return (self.t, *self.x)

    @property
    def variables(self):
        return (self.A, *self.critical_variables, *self.u, self.v)

    def rational_point(self):
        return {self.t:sp.Rational(1,4), **{x:0 for x in self.x},
                **dict(zip(self.u,(sp.Rational(1,2),0,0,0))),self.v:0}

    def integer_lift(self, env):
        return {**env,self.t:0,**{u:0 for u in self.u},self.v:0}

    def two_adic_constant(self, a):
        val = self.H.subs({self.A:a,self.t:0,**{x:0 for x in self.x}})
        if val % 2 != 0:
            raise AssertionError('Expected even constant')
        return int(val)//2


def from_residuals(A, h, x, Q):
    t = sp.Symbol('t')
    u = sp.symbols('u1:5')
    v = sp.Symbol('v')
    H = sp.expand(2*sum(sp.sympify(q).subs(h,1-4*t)**2 for q in Q)+2*t*(2*t-1))
    return Quartic(A,t,tuple(x),u,v,H)


def quartic(system):
    return from_residuals(system.A,system.h,system.wires,system.residuals)


def critical_ideal(H, variables, b):
    return [sp.diff(H,x) for x in variables]+[4*b*H-1]


def smooth_at(q, a, b):
    """Exact geometric smoothness check for a specialization (characteristic 0)."""
    H = q.H.subs(q.A,a)
    G = sp.groebner(critical_ideal(H,q.critical_variables,b),
                    *q.critical_variables,domain=sp.QQ,order='grevlex')
    return G.contains(sp.Integer(1))


def select_at(q, a):
    """Terminates for every input of this form by the critical-value lemma."""
    for b in count(2):
        if smooth_at(q,a,b):
            return b


def tail_certificate(q, b):
    """A nonzero polynomial in A in the critical ideal, or None.
    Lex elimination can be expensive; a nonzero certificate suffices.
    """
    G = sp.groebner(critical_ideal(q.H,q.critical_variables,b),
                    *q.critical_variables,q.A,domain=sp.QQ,order='lex')
    for f in G.polys:
        p = f.as_expr()
        if p != 0 and p.free_symbols <= {q.A}:
            return sp.Poly(p,q.A,domain=sp.QQ)
    return None


def select_tail(q):
    """Returns b, D, M such that D(a)!=0 (hence smoothness) for all a>=M."""
    for b in count(2):
        D = tail_certificate(q,b)
        if D is None:
            continue
        if D.degree() == 0:
            return b,D,0
        ratio = max(abs(c/D.LC()) for c in D.all_coeffs()[1:])
        M = 2+int(sp.ceiling(ratio))
        return b,D,M


def hensel_even_root(b, C, precision):
    """Unique even residue modulo 2**precision solving b*v*v-v+2*C=0."""
    if precision < 1:
        raise ValueError('precision must be positive')
    r = 0
    for k in range(1, precision):
        mod = 1 << (k+1)
        choices = [z for z in (r,r+(1<<k)) if (b*z*z-z+2*C)%mod == 0]
        assert len(choices)==1
        r = choices[0]
    assert (b*r*r-r+2*C)%(1<<precision)==0 and r%2==0
    return r
