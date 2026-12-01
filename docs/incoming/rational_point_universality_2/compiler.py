#!/usr/bin/env python3
"""Compilers and small exact checks for the rational-point realization note.
Requires Python 3.10+ and SymPy. The generic proofs are in paper.tex.
The examples do not instantiate the existential single-fold universal polynomial.
"""
from __future__ import annotations
import json
from pathlib import Path
from itertools import product
import sympy as sp

class GateCompiler:
    """Acyclic graph of integer polynomial operations; all constraints +/-1."""
    def __init__(self, inputs, prefix="g"):
        self.inputs = tuple(inputs)
        self.prefix = prefix
        self.used = set(self.inputs)
        self.gates = []  # (output, right side)
        self.constants = {}
        self.index = 0

    def gate(self, rhs):
        while True:
            v = sp.Symbol(f"{self.prefix}{self.index}")
            self.index += 1
            if v not in self.used:
                break
        self.used.add(v)
        self.gates.append((v, sp.expand(rhs)))
        return v

    def constant(self, n):
        n = int(n)
        if n in self.constants:
            return self.constants[n]
        if n in (-1, 0, 1):
            v = self.gate(sp.Integer(n))
        elif n < 0:
            v = self.gate(-self.constant(-n))
        else:
            half = self.constant(n // 2)
            v = self.add(half, half)
            if n % 2:
                v = self.add(v, self.constant(1))
        self.constants[n] = v
        return v

    def add(self, a, b):
        if a == b:  # a+a would produce a coefficient 2
            b = self.gate(b)
        return self.gate(a + b)

    def mul(self, a, b):
        return self.gate(a * b)

    def power(self, a, e):
        if not e:
            return self.constant(1)
        ans = a
        for bit in bin(e)[3:]:
            ans = self.mul(ans, ans)
            if bit == "1":
                ans = self.mul(ans, a)
        return ans

    def polynomial(self, expr):
        expr = sp.expand(expr)
        if not self.inputs:
            return self.constant(int(expr))
        p = sp.Poly(expr, *self.inputs, domain=sp.ZZ)
        if p.is_zero:
            return self.constant(0)
        terms = []
        for exps, coeff in p.terms():
            factors = [self.power(v, e) for v, e in zip(self.inputs, exps) if e]
            if coeff != 1 or not factors:
                factors.insert(0, self.constant(coeff))
            term = factors[0]
            for v in factors[1:]:
                term = self.mul(term, v)
            terms.append(term)
        out = terms[0]
        for t in terms[1:]:
            out = self.add(out, t)
        return out

    def compile(self, expressions):
        outputs = [self.polynomial(f) for f in expressions]
        variables = self.inputs + tuple(v for v, _ in self.gates)
        equations = [v-rhs for v, rhs in self.gates] + outputs
        for q in equations:
            p = sp.Poly(q, *sorted(q.free_symbols, key=str), domain=sp.ZZ) if q.free_symbols else sp.Poly(q, variables[0], domain=sp.ZZ)
            assert p.total_degree() <= 2 and set(p.coeffs()) <= {-1, 0, 1}
        return variables, tuple(equations)

    def lift(self, base):
        values = dict(base)
        for v, rhs in self.gates:
            values[v] = rhs.xreplace({k:sp.sympify(v) for k,v in values.items()})
        return values


def normalize(expressions, variables, parameters=()):
    """Only normalize if necessary to get degree <=2 (including parameters)."""
    variables, parameters = tuple(variables), tuple(parameters)
    inputs = parameters + variables
    fs = tuple(map(sp.sympify, expressions))
    if not inputs or all(sp.Poly(f, *inputs, domain=sp.ZZ).total_degree() <= 2 for f in fs):
        return variables, fs, None
    gc = GateCompiler(inputs, prefix="n")
    allvars, qs = gc.compile(fs)
    return allvars[len(parameters):], qs, gc


def fresh(names, used):
    """Create auxiliary symbols disjoint from previous variables/parameters."""
    used = set(used)
    ans = []
    for name in names:
        v = sp.Symbol(name)
        while v in used:
            v = sp.Symbol(str(v)+"_")
        ans.append(v)
        used.add(v)
    return tuple(ans)


def make_W(qs, zs, params=()):
    ts = fresh(("t1", "t2", "t3", "t4"), tuple(zs)+tuple(params))
    S = sum((q*q for q in qs), sp.S.Zero)
    W = sp.expand(S+sum(t*t for t in ts))
    return ts, sp.expand(S), W


def hypersurface(expressions, variables):
    zs, qs, gc = normalize(expressions, variables)
    ts, S, W = make_W(qs, zs)
    x, = fresh(("x",), zs+ts)
    allvars = (x,) + ts + zs
    k = 1
    while True:
        F = sp.expand(x**3+x-k*k*W**2)
        g = sp.groebner([x**3+x-k*k*S**2, 3*x*x+1]+[sp.diff(S, v) for v in zs], x, *zs, domain=sp.QQ)
        if g.contains(sp.Integer(1)):
            return {"vars":allvars, "z":zs, "t":ts, "x":x, "S":S, "W":W, "k":k, "F":F, "normalizer":gc}
        k += 1  # termination is proved in the note, not by an assumed bound


def integral_model(expressions, variables, parameters=()):
    params = tuple(parameters)
    zs, qs, norm = normalize(expressions, variables, params)
    ts, S, W = make_W(qs, zs, params)
    x,u,a,v,b,c = fresh(("x","u","a","v","b","c"), params+zs+ts)
    equations = (u*v-1, a**3+a-(u-1)**2, (3*a*a+1)*b-1,
                 x**3+x-4*u*u*W**2, (x+1)*c-1)
    av = params+zs+ts+(x,u,a,v,b,c)
    quad = GateCompiler(av, prefix="h")
    qvars, qeq = quad.compile(equations)
    return {"params":params,"vars":av,"z":zs,"t":ts,"S":S,"W":W,
            "x":x,"u":u,"a":a,"v":v,"b":b,"c":c,"equations":equations,
            "normalizer":norm,"quad":quad,"quadvars":qvars,"quadeq":qeq}


def four_squares_mod(a, modulus):
    """Deterministic meet-in-the-middle search for an integral residue lift."""
    pairs = {}
    for i,j in product(range(modulus), repeat=2):
        pairs.setdefault((i*i+j*j)%modulus, (i,j))
    for r, ij in pairs.items():
        kl = pairs.get((int(a)-r)%modulus)
        if kl is not None:
            return ij+kl
    raise AssertionError("Lagrange four-square theorem contradicted")


def modular_point(M, values, modulus):
    zvals = dict(values)
    target = -int(M["S"].subs(zvals))
    tv = four_squares_mod(target, modulus)
    zvals.update(zip(M["t"], tv))
    zvals.update({M["x"]:0,M["u"]:1,M["a"]:0,M["v"]:1,M["b"]:1,M["c"]:1})
    assert all(int(f.xreplace({k:sp.sympify(v) for k,v in zvals.items()}))%modulus == 0 for f in M["equations"])
    lift = M["quad"].lift(zvals)
    assert all(int(f.xreplace(lift))%modulus == 0 for f in M["quadeq"])
    return zvals


def run_tests():
    z = sp.Symbol("z")
    e = sp.Symbol("e")
    result = {"note":"Finite exact checks only; not a proof assistant certificate."}
    # Cubic identity for nonzero characteristic different from two.
    x = sp.Symbol("x")
    f = x**3+x
    assert sp.expand(3*f-x*sp.diff(f,x)) == 2*x
    c = sp.Symbol("c")
    # Char 2 localization makes x vanish scheme-theoretically.
    G2 = sp.groebner([f,(x+1)*c-1],x,c,modulus=2)
    assert G2.contains(x)
    result["characteristic_two_localization"] = [str(g.as_expr()) for g in G2.polys]
    # Both a soluble and a rationally insoluble source system (z^2=2).
    hs = []
    for P in (z**2-1,z**2-2):
        H = hypersurface([P],[z])
        assert sp.Poly(H["F"],*H["vars"]).total_degree() <= 8
        hs.append({"input":str(P),"k":H["k"],"degree":sp.Poly(H["F"],*H["vars"]).total_degree(),"F":str(H["F"])})
    result["hypersurface_groebner_certificates"] = hs
    # A fixed parameter family z^2=e. Check Jacobian minor at standard lifts.
    M = integral_model([z**2-e],[z],[e])
    cols = [M[key] for key in ("v","a","b","x","c")]
    J = sp.Matrix(M["equations"]).jacobian(cols)
    at = {M["x"]:0,M["u"]:1,M["a"]:0,M["v"]:1,M["b"]:1,M["c"]:1}
    determinant = sp.expand(J.subs(at).det())
    assert determinant == 1
    result["local_jacobian_minor"] = str(determinant)
    # Include small prime powers and composite moduli, including bad prime 2.
    lifts=[]
    for modulus in (2,3,4,5,7,8,9,11,16,23,25,27,32,35,49,64):
        point = modular_point(M,{e:2,z:0},modulus)
        lifts.append({"modulus":modulus,"parameter":2,"z":0,"t":[int(point[t]) for t in M["t"]]})
    result["modular_lifts"] = lifts
    # Check exact rational/integer lifts for e=1, z=+/-1.
    for basez in (-1,1):
        vals={e:1,z:basez,**{t:0 for t in M["t"]},**at}
        assert all(f.xreplace({k:sp.sympify(v) for k,v in vals.items()})==0 for f in M["equations"])
        lift=M["quad"].lift(vals)
        assert all(f.xreplace(lift)==0 for f in M["quadeq"])
    result["quadratic_presentation"]={"variables":len(M["quadvars"]),"equations":len(M["quadeq"]),"coefficient_set":sorted({int(c) for eq in M["quadeq"] for c in sp.Poly(eq,*sorted(eq.free_symbols,key=str)).coeffs()}),"max_degree":max(sp.Poly(eq,*sorted(eq.free_symbols,key=str)).total_degree() for eq in M["quadeq"])}
    # Nontrivial normalization: unique graph extension in a cubic example.
    zs,qs,gc=normalize([z**3+7*z-8],[z])
    for val in (-2,0,1,3):
        lift=gc.lift({z:val})
        assert all(q.xreplace(lift)==0 for q in qs[:-1])
        assert qs[-1].xreplace(lift)==val**3+7*val-8
    result["gate_normalization"]="unique gate lifts checked for z^3+7z-8"
    # Store exact reusable example model with all bounded-coefficient equations.
    example={"parameter":"e","source_equation":"z**2-e","variables":[str(v) for v in M["quadvars"]],"equations":[str(sp.expand(q)) for q in M["quadeq"]]}
    Path(__file__).with_name("example_quadrics.json").write_text(json.dumps(example,indent=2)+"\n")
    Path(__file__).with_name("verification.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))
    print("All finite exact checks passed.")

if __name__ == "__main__":
    run_tests()
