#!/usr/bin/env python3
"""Exact finite-dimensional checks for correlated_baths.tex.

Requires sympy and mpmath.  This is not a formalization of the capacity
theorems.  The arbitrary-block assertion follows analytically by tensoring
the verified one-site bath effects; the information-theory arguments are
proved in the paper, not inferred from these finite examples.
"""
from __future__ import annotations

import csv
import json
from pathlib import Path

import mpmath as mp
import sympy as sp

ROOT = Path(__file__).resolve().parent
checks: list[dict[str, str]] = []
c, s, p, nu, z, zb, w = sp.symbols("c s p nu z zb w", real=True)
I = sp.eye(2)
X = sp.Matrix([[0, 1], [1, 0]])
Z = sp.diag(1, -1)
U = sp.Matrix([[1, 0, 0, 0], [0, c, s, 0], [0, -s, c, 0], [0, 0, 0, 1]])


def reduce_entry(a: sp.Expr) -> sp.Expr:
    return sp.factor(sp.expand(a).subs(s**2, 1 - c**2))


def exact_zero(name: str, obj: sp.Matrix | sp.Expr) -> None:
    entries = list(obj) if isinstance(obj, sp.MatrixBase) else [obj]
    reduced = [reduce_entry(a) for a in entries]
    assert all(a == 0 for a in reduced), (name, reduced)
    checks.append({"name": name, "status": "passed", "method": "exact symbolic algebra"})


def bath_trace(a: sp.Matrix) -> sp.Matrix:
    return sp.Matrix(2, 2, lambda i, j: sum(a[2*i+e, 2*j+e] for e in range(2)))


exact_zero("unitarity with c^2+s^2=1", U.T * U - sp.eye(4))
exact_zero("Heisenberg X identity", U.T * sp.kronecker_product(X, I) * U
           - c * sp.kronecker_product(X, I) + s * sp.kronecker_product(Z, X))

rho = sp.Matrix([[1-p, z], [zb, p]])
tau = sp.diag(1-nu, nu)
out = bath_trace(U * sp.kronecker_product(rho, tau) * U.T)
t = c**2*p + (1-c**2)*nu
exact_zero("thermal channel equals stated GAD convention",
           out - sp.Matrix([[1-t, c*z], [c*zb, t]]))

for x in (-1, 1):
    vx = sp.Matrix([1, x]) / sp.sqrt(2)
    for y in (-1, 1):
        Piy = (I + y*X) / 2
        full = U.T * sp.kronecker_product(Piy, I) * U
        eff = sp.Matrix(2, 2, lambda a, b: sum(
            vx[i]*full[2*i+a, 2*j+b]*vx[j] for i in range(2) for j in range(2)))
        exact_zero(f"scalar bath effect x={x}, y={y}", eff - (1+c*x*y)*I/2)

# One direct two-use test uses an entangled bath with imaginary coherence.
# The symbolic one-use effect checks above cover every bath at all n.
Uq = U.subs({c: sp.Rational(3, 5), s: sp.Rational(4, 5)})
bell = sp.Matrix([1, 0, 0, sp.I]) / sp.sqrt(2)
bath = bell * bell.conjugate().T
local_U = sp.kronecker_product(Uq, Uq)
# Tensor basis change: S1,S2,E1,E2 -> S1,E1,S2,E2.
perm = sp.zeros(16)
for a in range(16):
    bits = [(a >> k) & 1 for k in (3, 2, 1, 0)]
    reordered = [bits[0], bits[2], bits[1], bits[3]]
    b = sum(bit << (3-k) for k, bit in enumerate(reordered))
    perm[b, a] = 1
U2 = perm.T * local_U * perm
for x1 in (-1, 1):
    for x2 in (-1, 1):
        sig = sp.kronecker_product(sp.Matrix([1, x1]), sp.Matrix([1, x2])) / 2
        joint = U2 * sp.kronecker_product(sig*sig.T, bath) * U2.T
        for y1 in (-1, 1):
            for y2 in (-1, 1):
                effect = sp.kronecker_product((I+y1*X)/2, (I+y2*X)/2, sp.eye(4))
                actual = sp.trace(effect*joint)
                expected = (1+sp.Rational(3, 5)*x1*y1)*(1+sp.Rational(3, 5)*x2*y2)/4
                exact_zero(f"entangled two-use bath {x1,x2}->{y1,y2}", actual-expected)

r = (nu-w/2)/(1-w)
exact_zero("compensating marginal", w/2 + (1-w)*r - nu)
exact_zero("compensating displacement", r-nu - w*(nu-sp.Rational(1, 2))/(1-w))

for nq, wq in [(sp.Rational(1, 10), sp.Rational(1, 20)),
               (sp.Rational(3, 4), sp.Rational(1, 8))]:
    rq = (nq-wq/2)/(1-wq)
    attack = wq*sp.eye(4)/4 + (1-wq)*sp.kronecker_product(
        sp.diag(1-rq, rq), sp.diag(1-rq, rq))
    exact_zero(f"two-site attack trace nu={nq}", sp.trace(attack)-1)
    exact_zero(f"two-site attack marginal nu={nq}", bath_trace(attack)-sp.diag(1-nq,nq))

mp.mp.dps = 60


def h2(t):
    if t <= 0 or t >= 1:
        return mp.mpf(0)
    return -(t*mp.log(t) + (1-t)*mp.log(1-t))/mp.log(2)


def objective(gamma, thermal, pop):
    det = gamma*thermal*(1-thermal)+gamma*(1-gamma)*(pop-thermal)**2
    root = mp.sqrt(max(mp.mpf(0), 1-4*det))
    return h2((1-gamma)*pop+gamma*thermal)-h2((1+root)/2)


def optimize(gamma, thermal):
    left, right = mp.mpf(0), mp.mpf(1)
    invphi = (mp.sqrt(5)-1)/2
    a, b = right-invphi*(right-left), left+invphi*(right-left)
    fa, fb = objective(gamma,thermal,a), objective(gamma,thermal,b)
    for _ in range(350):
        if fa < fb:
            left,a,fa=a,b,fb
            b=left+invphi*(right-left)
            fb=objective(gamma,thermal,b)
        else:
            right,b,fb=b,a,fa
            a=right-invphi*(right-left)
            fa=objective(gamma,thermal,a)
    opt=(left+right)/2
    return opt, objective(gamma,thermal,opt)


rows=[]
gamma=mp.mpf('0.5')
robust=1-h2((1-mp.sqrt(1-gamma))/2)
for ns in ['0','0.01','0.1','0.25','0.5','0.75','0.9','0.99','1']:
    thermal=mp.mpf(ns)
    opt,cap=optimize(gamma,thermal)
    rows.append({"gamma":"0.5", "nu":ns,
                 "optimal_excitation":mp.nstr(opt,20),
                 "product_bath_capacity":mp.nstr(cap,20),
                 "unrestricted_correlated_bath_capacity":mp.nstr(cap if ns in ['0','1'] else robust,20),
                 "hot_reference_capacity":mp.nstr(robust,20)})
    if thermal != mp.mpf('0.5'):
        assert objective(gamma,thermal,mp.mpf('0.5')) > robust

with (ROOT/'capacity_examples.csv').open('w',newline='') as stream:
    writer=csv.DictWriter(stream,fieldnames=list(rows[0]))
    writer.writeheader(); writer.writerows(rows)

# Independent numerical sanity checks of the quantitative correlation bound.
numeric_bounds=0
for ns in ['0.01','0.1','0.25','0.5','0.75','0.9','0.99']:
    nv=mp.mpf(ns); m=min(nv,1-nv)
    L=-1-mp.log(nv*(1-nv),2)/2
    K=L+1/(2*nv*(1-nv)*mp.log(2))
    for f in ['0.01','0.1','0.5','1']:
        wv=m*mp.mpf(f); rv=(nv-wv/2)/(1-wv)
        E=h2(nv)-wv-(1-wv)*h2(rv)
        assert E >= -mp.mpf('1e-55') and E <= K*wv+mp.mpf('1e-55')
        numeric_bounds += 1

result={
    "exact_checks":len(checks),
    "checks":checks,
    "numerical_bound_checks":numeric_bounds,
    "numerical_precision_decimal_digits":mp.mp.dps,
    "capacity_table_rows":len(rows),
    "all_passed":True,
    "limitations":"Finite algebraic verification only; capacity and asymptotic arguments are analytic in correlated_baths.tex; no Lean formalization."
}
(ROOT/'verification_results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({"exact_checks":len(checks),"numeric_bound_checks":numeric_bounds,
                  "all_passed":True,"hot_capacity_gamma_half":mp.nstr(robust,20)},indent=2))
