#!/usr/bin/env python3
"""Exact quadratic-chart compiler for the octic distance-spectrum construction.

Use --candidate-only ONLY to skip the complex-smoothness test. The JSON
output then expressly does not certify smoothness. The construction is a
compiler, not a solver of rational Diophantine systems.
"""
from __future__ import annotations
import argparse, json, math
from pathlib import Path
import sympy as sp


def sq(xs):
    return sum((x*x for x in xs), sp.Integer(0))


def integer_poly(expr, variables):
    p = sp.Poly(expr, *variables, domain=sp.QQ)
    _, p = p.clear_denoms(convert=True)
    return p.as_expr()


def from_sparse(item, variables):
    """Each term is [integer coefficient, exponent vector]."""
    ans = sp.Integer(0)
    for coeff, exps in item:
        if type(coeff) is not int or len(exps) != len(variables) or any(type(e) is not int or e < 0 for e in exps):
            raise ValueError('invalid coefficient or exponents')
        if sum(exps) > 2:
            raise ValueError('input is not quadratic')
        ans += coeff*sp.prod(x**e for x,e in zip(variables,exps))
    return sp.expand(ans)


def homogenize(expr, src, new, t):
    p = sp.Poly(expr, *src, domain=sp.QQ)
    return sp.expand(sum(coeff*t**(2-sum(exps))*sp.prod(x**e for x,e in zip(new,exps))
                         for exps, coeff in p.terms() if coeff))


def compact_chart(qs, src, lam=sp.Rational(1)):
    if not lam.is_Rational or lam <= 0 or len(src) < 1:
        raise ValueError('positive rational lambda and at least one source variable required')
    m = len(src)
    s,t,h = sp.symbols('s t h')
    x = sp.symbols(f'x0:{m}')
    u,v = sp.symbols('u0:4'), sp.symbols('v0:4')
    w = (t,*x,*u,h,*v)
    gs = [homogenize(q,src,x,t) for q in qs] + [
        x[0]-t*s, t-sq(x)-sq(u), 2*t+2*h*h-1, sq(w)-1]
    # The same symbol names now denote the scaled w coordinates.
    gs = [integer_poly(g.subs({a:a/lam for a in w}, simultaneous=True), (s,*w)) for g in gs]
    return (s,*w), gs


def build_octic(gs, chart_vars, eps=sp.Rational(1,2)):
    if not eps.is_Rational or not 0 < eps <= sp.Rational(1,2):
        raise ValueError('epsilon must be rational in (0,1/2]')
    N = len(chart_vars)
    y = sp.symbols(f'y0:{N}')
    z = sp.Symbol('z')
    b,c = sp.symbols('b0:3'),sp.symbols('c0:3')
    base = (*y,z)
    X = (*base,*b,*c)
    residuals = [homogenize(g,chart_vars,y,1-z) for g in gs]
    P0 = sp.expand(sq(residuals))
    R0 = sq(base)
    P = sp.expand(P0+sq(b)+2*sq(c))
    R = sq(X)
    C0 = max(1,sum(abs(co) for co in sp.Poly(P,*X,domain=sp.ZZ).coeffs()))
    M0 = int(sp.ceiling(1000*C0*len(X)/eps))
    return dict(X=X, base=base, b=b,c=c,P0=P0,R0=R0,P=P,R=R, M0=M0,C0=C0,eps=eps,
                residuals=residuals, chart_vars=chart_vars,gs=gs)


def smoothness_test(data,M):
    """Three exact compressed Jacobian tests. True iff smooth over C."""
    base,P0,R0 = data['base'],data['P0'],data['R0']
    k,j,T = sp.symbols('k j T')
    results = []
    for name, weight in [('inactive',None),('b_active',1),('c_active',2)]:
        if weight is None:
            R,P,K = R0,P0,k
            variables = (*base,k,j)
        else:
            R,P,K = R0+T,P0+weight*T,sp.Integer(weight)
            variables = (*base,T,j)
        eqs = [2*M*M*(R**4-1)-P**2, K*P-4*M*M*R**3, P*j-1]
        eqs += [K*sp.diff(R0,x)-sp.diff(P0,x) for x in base]
        G=sp.groebner(eqs,*variables,domain=sp.QQ,order='grevlex')
        unit = len(G.polys)==1 and G.polys[0].as_expr()==1
        results.append(dict(branch=name,unit_ideal=bool(unit),basis_size=len(G.polys)))
    return all(r['unit_ideal'] for r in results), results


def select_scale(data, candidate_only=False):
    M = data['M0']
    if candidate_only:
        return M,None
    while True:
        ok,branches=smoothness_test(data,M)
        if ok:
            return M,branches
        M += 1


def export(data,M,branches,mode,lam):
    X=data['X']
    return dict(mode=mode,lambda_=str(lam),epsilon=str(data['eps']),dimension=len(X),
                variables=list(map(str,X)),pole=[int(str(x)=='z') for x in X],
                chart_variables=list(map(str,data['chart_vars'])),
                chart_equations=list(map(str,data['gs'])),
                homogenized_residuals=list(map(str,data['residuals'])),
                P=str(data['P']),R=str(data['R']),M=M,
                H_factored=f'2*{M}**2*(({data["R"]})**4-1)-({data["P"]})**2',
                coefficient_l1=str(data['C0']),
                scale_delta=str(sp.Rational(len(X))*data['C0']**2/M**2),
                complex_smoothness_certified=branches is not None, smoothness_branches=branches)


def stereo(a):
    r=sq(a)
    return tuple(2*x/(1+r) for x in a)+((r-1)/(r+1),)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--candidate-only',action='store_true')
    parser.add_argument('--direct-chart',action='store_true',help='Skip compact chart; for diagnostic examples only')
    args=parser.parse_args()
    inp=json.loads(args.source.read_text())
    n=inp['nvars']
    if type(n) is not int or n<1: raise ValueError('nvars must be a positive integer')
    src=sp.symbols(f'a0:{n}')
    qs=[from_sparse(q,src) for q in inp['quadratics']]
    lam=sp.Rational(inp.get('lambda','1'))
    eps=sp.Rational(inp.get('epsilon','1/2'))
    if args.direct_chart:
        chart,gs=src,qs
    else:
        chart,gs=compact_chart(qs,src,lam)
    data=build_octic(gs,chart,eps)
    M,branches=select_scale(data,args.candidate_only)
    output=export(data,M,branches,'direct_chart' if args.direct_chart else 'compact_distance',lam)
    args.output.write_text(json.dumps(output,indent=2)+'\n')
    print(f'wrote {args.output}; dimension={len(data["X"])}; M={M}; complex smoothness certified={branches is not None}')

if __name__=='__main__':
    main()
