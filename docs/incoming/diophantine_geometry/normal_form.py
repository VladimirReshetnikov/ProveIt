#!/usr/bin/env python3
"""Exact symbolic implementation of the degree-eight and degree-five transfers.

Requires Python 3.10+ and SymPy 1.14 (no network or Sage needed).
This is a compiler, not a solver for rational or integer Diophantine equations.
Run: python normal_form.py --demo --output examples.json
Optional input: --input polynomial.json, with format documented in README.md.
"""
import argparse
import itertools
import json
import math
from pathlib import Path
import sympy as sp


class Names:
    def __init__(self, used):
        self.used = {str(v) for v in used}
        self.counter = 0

    def fresh(self, stem):
        while True:
            self.counter += 1
            name = f"{stem}_{self.counter}"
            if name not in self.used:
                self.used.add(name)
                return sp.Symbol(name)


def quadraticize(f, inputs):
    """Represent f=0 by quadratics, with unique gate and padding extension.

    Multiplication gates only; the signed output is an integral linear form.
    Consequently gate values are nonnegative on nonnegative inputs.
    The final dummy w^2=0 ensures degree(P)=4 even for constant inputs.
    """
    inputs = tuple(inputs)
    if len(set(inputs)) != len(inputs) or any(not isinstance(x, sp.Symbol) for x in inputs):
        raise ValueError("inputs must be distinct symbols")
    f = sp.expand(f)
    if f.free_symbols - set(inputs):
        raise ValueError("undeclared variable")
    names = Names(inputs)
    gates = []
    equations = []
    memo = {}

    def mul(a, b):
        if a == 1:
            return b
        if b == 1:
            return a
        key = tuple(sorted((a, b), key=str))
        if key not in memo:
            g = names.fresh("gate")
            rhs = a * b
            gates.append((g, rhs))
            equations.append(g - rhs)
            memo[key] = g
        return memo[key]

    def power(x, k):
        if k == 0:
            return sp.S.One
        if k == 1:
            return x
        z = power(x, k // 2)
        zz = mul(z, z)
        return mul(zz, x) if k % 2 else zz

    terms = sp.Poly(f, *inputs, domain=sp.ZZ).terms() if inputs else [((), sp.Integer(f))]
    output = 0
    for exps, coeff in terms:
        if coeff == 0:
            continue
        mon = sp.S.One
        for x, k in zip(inputs, exps):
            mon = mul(mon, power(x, k))
        output += coeff * mon
    equations.append(sp.sympify(output))
    dummy = names.fresh("pad")
    equations.append(dummy**2)
    base = inputs + tuple(g for g, _ in gates) + (dummy,)
    P = sp.expand(sum(q*q for q in equations))
    assert sp.Poly(P, *base).total_degree() == 4
    return {"f": f, "inputs": inputs, "gates": gates, "equations": equations,
            "dummy": dummy, "base": base, "P": P, "names": names}


def is_unit_basis(G):
    return len(G.polys) == 1 and G.polys[0].as_expr() == 1


def select_scale(P, variables):
    """Find positive a with no critical point of P at 27*a^4*P^4+4=0.

    Correct over algebraic closure by the Nullstellensatz; the proof of
    termination is in the paper. For quartic P, a <= 3**len(variables)+1.
    The optional regression uses a general (non-SOS) cubic P.
    """
    grad = [sp.diff(P, x) for x in variables]
    G = sp.groebner(grad, *variables, domain=sp.QQ, order="grevlex")
    if is_unit_basis(G):
        return 1, [], [str(p.as_expr()) for p in G.polys]
    # Reduce the power before adjoining the branch polynomial, to keep it small.
    p1 = G.reduce(P)[1]
    p2 = G.reduce(sp.expand(p1*p1))[1]
    p4 = G.reduce(sp.expand(p2*p2))[1]
    basis = [p.as_expr() for p in G.polys]
    rejected = []
    a = 1
    while True:
        branch = sp.expand(27*a**4*p4 + 4)
        test = sp.groebner([*basis, branch], *variables, domain=sp.QQ, order="grevlex")
        if is_unit_basis(test):
            return a, rejected, [str(p.as_expr()) for p in test.polys]
        rejected.append(a)
        a += 1


def compile_forms(f, inputs):
    d = quadraticize(f, inputs)
    P, base, names = d["P"], d["base"], d["names"]
    a, rejected, certificate = select_scale(P, base)
    X = names.fresh("X")
    ts = tuple(names.fresh("t") for _ in range(4))
    H = a*P + sum(t*t for t in ts)
    F = X**3 + X - H**2
    u, Y = names.fresh("u"), names.fresh("Y")
    B = 1 + P + u*u
    G = Y*B-1
    return dict(d, a=a, rejected=rejected, smoothness_basis=certificate,
                X=X, ts=ts, H=H, F=F, u=u, Y=Y, B=B, G=G)


def gate_extension(d, values):
    env = dict(zip(d["inputs"], map(sp.Rational, values)))
    for g, rhs in d["gates"]:
        env[g] = rhs.subs(env)
    env[d["dummy"]] = sp.S.Zero
    return env


def four_squares_mod(target, modulus):
    """Find four square residues summing to target mod modulus (finite test)."""
    target %= modulus
    squares = {}
    for x in range(modulus):
        squares.setdefault(x*x % modulus, x)
    pairs = {}
    for r, x in squares.items():
        for s, y in squares.items():
            pairs.setdefault((r+s) % modulus, (x, y))
    for residue, pair in pairs.items():
        if (target-residue) % modulus in pairs:
            return pair + pairs[(target-residue) % modulus]
    raise AssertionError("four-square search failed")


def check(d):
    """Check finite examples exactly; not an automated proof of the theorems."""
    P, F, G, a = d["P"], d["F"], d["G"], d["a"]
    base, X, ts, u, Y = d["base"], d["X"], d["ts"], d["u"], d["Y"]
    assert sp.Poly(F, *base, X, *ts).total_degree() == 8
    assert sp.Poly(G, *base, u, Y).total_degree() == 5
    grid = tuple(map(sp.Rational, [-2, -1, "-1/2", 0, "1/2", 1, 2]))
    tested = roots = 0
    # A bounded test of the exact compiler identity P=f^2 on gate extensions.
    for point in itertools.islice(itertools.product(grid, repeat=len(d["inputs"])), 500):
        env = gate_extension(d, point)
        fv = d["f"].subs(env)
        pv = P.subs(env)
        assert pv == fv*fv
        assert all(q.subs(env) == 0 for q in d["equations"][:-2])
        assert F.subs({**env, X: 0, **dict.fromkeys(ts, 0)}) == -(a*fv*fv)**2
        assert G.subs({**env, u: 0, Y: 1}) == fv*fv
        tested += 1
        roots += int(fv == 0)
    # Independent Jacobian check for the reduced critical ideal; a unit ideal
    # in Q[base] rules out all algebraic-closure singularities by the proof.
    singular_test = sp.groebner([*(sp.diff(P, z) for z in base),
                                sp.expand(27*a**4*P**4+4)], *base,
                               domain=sp.QQ, order="grevlex")
    assert is_unit_basis(singular_test)
    local = []
    # Choose integral base coordinates (not necessarily valid circuit gates).
    for base_value in (0, 1, -2):
        pv = int(P.subs(dict.fromkeys(base, base_value)))
        for p in (2, 3, 5, 7, 11, 13):
            mod = p**2
            tv = four_squares_mod(-a*pv, mod)
            h = a*pv+sum(t*t for t in tv)
            assert h % mod == 0
            assert (-h*h) % mod == 0 and 1 % p == 1
            uu = 0 if (1+pv) % p else 1
            b = 1+pv+uu**2
            yy = pow(b, -1, mod)
            assert (yy*b-1) % mod == 0 and math.gcd(b,p) == 1
            local.append(dict(base_value=base_value, prime=p, modulus=mod,
                              t=list(tv), X=0, u=uu, Y=yy))
    return dict(grid_points=tested, grid_roots=roots, local_checks=local,
                independent_critical_basis=[str(p.as_expr()) for p in singular_test.polys])


def report(d, tests):
    return dict(input=str(d["f"]), input_variables=list(map(str,d["inputs"])),
                base=list(map(str,d["base"])), gates=[[str(g),str(rhs)] for g,rhs in d["gates"]],
                quadratics=list(map(str,d["equations"])), P=str(d["P"]),
                a=d["a"], rejected_scales=d["rejected"],
                critical_basis=d["smoothness_basis"],
                rational_variables=list(map(str,(*d["base"],d["X"],*d["ts"]))),
                rational_equation=str(d["F"]), rational_degree=8,
                integral_variables=list(map(str,(*d["base"],d["u"],d["Y"]))),
                integral_equation=str(d["G"]), integral_degree=5, tests=tests)


def parse_input(path):
    obj = json.loads(Path(path).read_text())
    names = obj["variables"]
    if not isinstance(names,list) or len(names)!=len(set(names)) or any(not isinstance(n,str) or not n.isidentifier() for n in names):
        raise ValueError("variables must be distinct identifiers")
    xs = tuple(map(sp.Symbol,names))
    f = sp.S.Zero
    for term in obj["terms"]:
        c, powers = term["coeff"], term["powers"]
        if type(c) is not int or len(powers)!=len(xs) or any(type(k) is not int or k<0 for k in powers):
            raise ValueError("invalid monomial")
        f += c*sp.prod(x**k for x,k in zip(xs,powers))
    return f,xs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--demo", action="store_true")
    modes.add_argument("--input")
    parser.add_argument("--output",default="examples.json")
    args=parser.parse_args()
    x,y,z,u,v = sp.symbols("x y z u v")
    cases = [(x*x-2,(x,)),(x*x-1,(x,)),(x*x+y*y+1,(x,y)),
             (x*y-1,(x,y)),(sp.S.Zero,()),(sp.S.One,())] if args.demo else [parse_input(args.input)]
    out=[]
    for f,xs in cases:
        d=compile_forms(f,xs)
        tests=check(d)
        out.append(report(d,tests))
        print(f"PASS {f}: a={d['a']}, base={len(d['base'])}, "
              f"grid={tests['grid_points']}, mod checks={len(tests['local_checks'])}")
    payload={"sympy_version":sp.__version__,"cases":out}
    if args.demo:
        # A non-SOS cubic with critical values v^4=-4/27, so a=1 really fails.
        P=x+u*(z-x*x)+v*(27*z*z+4)
        a,rejected,basis=select_scale(P,(x,z,u,v))
        assert a==2 and rejected==[1] and basis==["1"]
        payload["negative_control"]={"P":str(P),"rejected":rejected,"accepted":a,"basis":basis,
                                     "note":"Not a sum of squares; tests rejection of a genuinely bad scale."}
        print("PASS negative control: rejected singular scale a=1, accepted a=2")
    Path(args.output).write_text(json.dumps(payload,indent=2)+"\n")
    print(f"Wrote {args.output}")


if __name__=="__main__":
    main()
