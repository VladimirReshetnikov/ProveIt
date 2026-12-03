#!/usr/bin/env python3
"""Reproduce exact checks and numerical diagnostics for the sharp batch constant.

The symbolic identities and finite checks below are regression evidence for the
new proof.  They do not verify the imported asymptotic sum formula.  Numerical
price searches are diagnostics, not certificates of a global optimum.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import platform
import subprocess
import sys
from pathlib import Path

import numpy as np
import scipy
from scipy.integrate import quad
from scipy.optimize import minimize
from numpy.polynomial.legendre import leggauss
import sympy as sp


CONSTANT = 3 * math.log(2) - 2
AREA = math.pi * CONSTANT
DIMENSION_CONSTANT = 3/4 - 9*math.sqrt(3)/(8*math.pi)
DIMENSION_AREA = math.pi * DIMENSION_CONSTANT
DEFAULT_REPO = Path('ProveIt')
SOURCE_PATHS = [
    'docs/theorems/README.md',
    'docs/theorems/packages/theoretical-computer-science/heterogeneous_matrix_batches/paper.tex',
    'docs/theorems/packages/theoretical-computer-science/heterogeneous_matrix_batches/README.md',
    'docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/paper/paper.tex',
    'docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/IMPORTED_INPUT.md',
    'docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md',
    'docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md',
]


def area_density(w: np.ndarray) -> np.ndarray:
    """Metric area density in coordinates (w1,w2), w3=1-w1-w2."""
    w = np.asarray(w, dtype=float)
    return np.sqrt(np.prod(w, axis=-1)) / np.prod(1 - w, axis=-1)


def price(w: np.ndarray) -> np.ndarray:
    w = np.asarray(w, dtype=float)
    kappa = 1.0 / (np.sum(1.0 / w, axis=-1) - 1.0)
    return kappa[..., None] / w


def quadrature(delta: float, order: int):
    """Positive tensor Gauss quadrature on the truncated simplex."""
    z, q = leggauss(order)
    u = (z + 1) / 2
    q = q / 2
    uu, vv = np.meshgrid(u, u, indexing='ij')
    s = 1 - 3 * delta
    w = np.stack((delta + s * uu,
                  delta + s * (1 - uu) * vv,
                  delta + s * (1 - uu) * (1 - vv)), axis=-1).reshape(-1, 3)
    weights = (s * s * (1 - uu) * q[:, None] * q[None, :]).ravel()
    weighted_density = weights * area_density(w)
    return w, weighted_density, float(weighted_density.sum())


def normalized_response(v, lam, w, weighted_density, volume):
    v = np.asarray(v, dtype=float)
    a = price(v)
    loss = np.sum(a * (w - v) ** 2, axis=1)
    return float(np.dot(weighted_density, np.exp(-lam * loss)) / volume)


def exact_checks():
    x, y, u, v = sp.symbols('x y u v')
    w = (x, y, 1 - x - y)
    z = (u, v, 1 - u - v)
    p = sp.prod(z)
    q = z[0]*z[1] + z[0]*z[2] + z[1]*z[2]
    kappa = p / (q - p)
    a = [kappa / zi for zi in z]
    m = sp.Matrix([[a[0]+a[2], a[2]], [a[2], a[1]+a[2]]])
    checks = {}

    def zero(name, expression):
        simplified = sp.factor(expression)
        if simplified != 0:
            raise AssertionError(f'{name}: {simplified}')
        checks[name] = {'passed': True, 'symbolic_residual': '0'}

    zero('loss_identity',
         1-sum((1-wj**2)*aj for wj, aj in zip(w, a))
         -sum(aj*(wj-zj)**2 for wj,zj,aj in zip(w,z,a)))
    zero('quadratic_matrix_determinant', m.det() - p/(q-p)**2)
    zero('density_denominator_factorization', sp.prod(1-zj for zj in z)-(q-p))
    zero('price_normalization', sum(a)-kappa-1)

    logs = (w[1]+w[0]*w[2], w[2]+w[0]*w[1], w[0]+w[1]*w[2])
    zero('integer_shape_log_pair_1', logs[0]+logs[1]-(1-w[0]**2))
    zero('integer_shape_log_pair_2', logs[1]+logs[2]-(1-w[1]**2))
    zero('integer_shape_log_pair_3', logs[2]+logs[0]-(1-w[2]**2))

    r = sp.symbols('r', nonnegative=True)
    reduced_integrand = r*r*(1-r)/((1+r)*(1+r*r))
    partial_fractions = -1+1/(1+r)+r/(1+r*r)
    zero('area_partial_fractions', reduced_integrand-partial_fractions)
    integral = sp.integrate(partial_fractions, (r,0,1))
    zero('area_exact_value', 2*integral-(3*sp.log(2)-2))
    checks['exact_area'] = str(sp.pi*(3*sp.log(2)-2))

    # Closed-form integration for the dimension-cap area.
    # x is the maximal simplex coordinate.  Work on 1/3 < x < 1/2.
    xx = sp.symbols('xx',positive=True)
    zeta = (3*xx-1)/((1+xx)*sp.sqrt(1-2*xx))
    theta_prime = 3/(2*(1-xx)*sp.sqrt(1-2*xx))
    zero('dimension_angle_derivative', sp.diff(sp.atan(zeta),xx)-theta_prime)
    bcoef = 2*(1-xx)/(1+xx)**3
    qprimitive = 2*xx/(1+xx)**2
    zero('dimension_integration_by_parts_primitive',sp.diff(qprimitive,xx)-bcoef)
    acoef = (3*xx-1)*sp.sqrt(1-2*xx)/(1-xx**2)**2
    residual = (1-2*xx+3*xx**2)/((1-xx**2)**2*sp.sqrt(1-2*xx))
    zero('dimension_integration_by_parts_residual',qprimitive*theta_prime-acoef-residual)
    rr = sp.symbols('rr',nonnegative=True)
    r_integrand = 4*(3*rr**4-2*rr**2+3)/((3-rr**2)**2*(1+rr**2)**2)
    r_primitive = 4*rr/((3-rr**2)*(1+rr**2))
    zero('dimension_rational_primitive',sp.diff(r_primitive,rr)-r_integrand)
    zero('dimension_residual_endpoint',r_primitive.subs(rr,1/sp.sqrt(3))-3*sp.sqrt(3)/8)
    tail = sp.integrate(sp.pi*(1-xx)/(1+xx)**3,(xx,sp.Rational(1,2),1))
    zero('dimension_tail_integral',tail-sp.pi/36)
    dimension_area = 3*(sp.pi/36+2*sp.pi/9-3*sp.sqrt(3)/8)
    zero('dimension_total_area',dimension_area-(3*sp.pi/4-9*sp.sqrt(3)/8))
    checks['dimension_exact_area'] = str(3*sp.pi/4-9*sp.sqrt(3)/8)

    # Check the finite boundary-net covering construction on rational data.
    cases = 0
    for mesh in range(3, 41):
        for denominator in range(1, 11):
            for i in range(denominator+1):
                for j in range(denominator-i+1):
                    target = [sp.Rational(i,denominator), sp.Rational(j,denominator),
                              sp.Rational(denominator-i-j,denominator)]
                    k = [1+int(sp.floor((mesh-3)*t)) for t in target]
                    remaining = mesh-sum(k)
                    assert 0 <= remaining <= 2
                    for index in range(remaining):
                        k[index] += 1
                    rounded = [sp.Rational(ki,mesh) for ki in k]
                    assert sum(rounded) == 1 and min(rounded) > 0
                    assert max(abs(vi-wi) for vi,wi in zip(rounded,target)) <= sp.Rational(4,mesh)
                    cases += 1
    checks['rational_boundary_grid_rounding'] = {'passed':True,'cases':cases}
    return checks


def area_checks():
    reduced, reduced_err = quad(
        lambda r: 2*math.pi*r*r*(1-r)/((1+r)*(1+r*r)), 0,1,
        epsabs=2e-13, epsrel=2e-13)
    inner_errors = []
    def inner(x):
        value, error = quad(
            lambda y: math.sqrt(max(0,x*y*(1-x-y))) / ((1-x)*(1-y)*(x+y)),
            0,1-x,epsabs=5e-11,epsrel=5e-11)
        inner_errors.append(error)
        return value
    direct, outer_err = quad(inner,0,1,epsabs=5e-10,epsrel=5e-10)
    assert abs(reduced-AREA) < 1e-11
    assert abs(direct-AREA) < 2e-8
    cuts = []
    for delta in (0.1,0.05,0.02,0.01,0.005,0.002):
        _, _, volume = quadrature(delta,192)
        cuts.append({'delta':delta,'metric_area':volume,'coefficient':volume/math.pi})
    def dimension_inner(x):
        return quad(lambda y:math.sqrt(max(0,x*y*(1-x-y))) /
                    ((1-x)*(x+y*(1-x-y))**2),
                    max(0,1-2*x),min(x,1-x),epsabs=2e-11,epsrel=2e-11)[0]
    dimension_chamber_1, dimension_error_1 = quad(dimension_inner,1/3,1/2,
                                               epsabs=2e-10,epsrel=2e-10)
    dimension_chamber_2, dimension_error_2 = quad(dimension_inner,1/2,1,
                                               epsabs=2e-10,epsrel=2e-10)
    dimension_direct = 3*(dimension_chamber_1+dimension_chamber_2)
    assert abs(dimension_direct-DIMENSION_AREA) < 2e-8
    return {
        'constant_exact':'3*log(2)-2',
        'constant_decimal':CONSTANT,
        'area_exact':'pi*(3*log(2)-2)',
        'area_decimal':AREA,
        'one_dimensional_quadrature':reduced,
        'one_dimensional_reported_error':reduced_err,
        'two_dimensional_quadrature':direct,
        'two_dimensional_outer_reported_error':outer_err,
        'two_dimensional_max_inner_reported_error':max(inner_errors),
        'cutoff_areas':cuts,
        'dimension_cap':{
            'constant_exact':'3/4-9*sqrt(3)/(8*pi)',
            'constant_decimal':DIMENSION_CONSTANT,
            'area_exact':'3*pi/4-9*sqrt(3)/8',
            'area_decimal':DIMENSION_AREA,
            'two_dimensional_chamber_quadrature':dimension_direct,
            'chamber_x_one_third_to_one_half':dimension_chamber_1,
            'chamber_x_one_half_to_one':dimension_chamber_2,
            'outer_reported_errors':[dimension_error_1,dimension_error_2],
            'normalization':'Supremum gain divided by natural log of the maximum matrix dimension.',
        },
    }


def diagnostic_maximum(delta, lam, coarse_order=48, fine_order=144):
    """Search many prices and refine the best candidates; no global certificate."""
    wc, qc, vc = quadrature(delta,coarse_order)
    denom = 30
    grid = [[i/denom,j/denom,(denom-i-j)/denom]
            for i in range(1,denom-1) for j in range(1,denom-i)]
    # Explicit near-boundary candidates guard against an interior-only screen.
    for small in (1e-6,1e-4,1e-3,0.003,0.01,delta/2,delta):
        for t in np.linspace(.05,.95,19):
            v = [small,(1-small)*t,(1-small)*(1-t)]
            grid.extend([v,[v[1],v[0],v[2]],[v[1],v[2],v[0]]])
    grid = np.array(grid)
    responses = np.array([normalized_response(v,lam,wc,qc,vc) for v in grid])
    seeds = [np.array([1/3,1/3,1/3])]
    for index in np.argsort(responses)[::-1]:
        candidate = np.sort(grid[index])
        if all(np.linalg.norm(candidate-np.sort(seed)) > .015 for seed in seeds):
            seeds.append(candidate)
        if len(seeds) >= 6:
            break
    w, q, volume = quadrature(delta,fine_order)
    b = 1-w*w
    scale = lam*volume/math.pi

    def objective(x):
        v = np.array([x[0],x[1],1-x[0]-x[1]])
        if np.min(v) <= 0:
            return 1e6, np.zeros(2)
        kap = 1/(np.sum(1/v)-1)
        a = kap/v
        response_terms = q*np.exp(-lam*np.sum(a*(w-v)**2,axis=1))/volume
        result = float(response_terms.sum())
        da_dx = kap**2*(1/v[0]**2-1/v[2]**2)/v-kap*np.array([1,0,-1])/v**2
        da_dy = kap**2*(1/v[1]**2-1/v[2]**2)/v-kap*np.array([0,1,-1])/v**2
        df_da = lam*np.sum(response_terms[:,None]*b,axis=0)
        grad = np.array([np.dot(df_da,da_dx),np.dot(df_da,da_dy)])
        return -scale*result,-scale*grad

    found = []
    for seed in seeds:
        opt = minimize(objective,seed[:2],method='SLSQP',jac=True,
            bounds=[(1e-8,1-2e-8),(1e-8,1-2e-8)],
            constraints=[{'type':'ineq','fun':lambda x:1-1e-8-x.sum(),
                          'jac':lambda x:np.array([-1.,-1.])}],
            options={'ftol':1e-11,'maxiter':150})
        vv = np.array([opt.x[0],opt.x[1],1-opt.x.sum()])
        if vv.min() > 0:
            value = normalized_response(vv,lam,w,q,volume)
            found.append((value,vv,bool(opt.success)))
        value = normalized_response(seed,lam,w,q,volume)
        found.append((value,seed,True))
    boundaries = [float(np.dot(q,np.exp(-lam*w[:,j]**2))/volume) for j in range(3)]
    best = max(found,key=lambda item:item[0])
    wr, qr, refined_volume = quadrature(delta,fine_order+48)
    refined = normalized_response(best[1],lam,wr,qr,refined_volume)
    refined_boundaries = [float(np.dot(qr,np.exp(-lam*wr[:,j]**2))/refined_volume)
                          for j in range(3)]
    boundary_max = max(refined_boundaries)
    response = max(refined,boundary_max)
    previous_response = max(best[0],max(boundaries))
    return {
        'delta':delta,'L':lam,
        'fine_quadrature_order':fine_order,'refinement_order':fine_order+48,
        'truncated_metric_area':refined_volume,
        'limiting_ratio_coefficient':refined_volume/math.pi,
        'candidate_max_response':response,
        'candidate_price_shape':best[1].tolist() if refined>=boundary_max else None,
        'coordinate_price_responses':refined_boundaries,
        'scaled_candidate_max_response':lam*refined_volume*response/math.pi,
        'inverse_candidate_response_divided_by_L':1/(lam*response),
        'refinement_relative_change':abs(response-previous_response)/max(abs(response),1e-300),
        'best_optimizer_reported_success':best[2],
        'interpretation':'Largest response found by a finite search and local optimization; not a certified global maximum. Its reciprocal is not a proved finite-L lower bound.'
    }


def numerical_diagnostics(quick=False):
    rows = []
    deltas = (.02,) if quick else (.08,.04,.02,.01)
    levels = (64,256,1024) if quick else (64,256,1024,4096,16384)
    for delta in deltas:
        for level in levels:
            order = 128 if quick else (256 if level>4096 else 160)
            row = diagnostic_maximum(delta,level,fine_order=order)
            rows.append(row)
            print(f'diagnostic delta={delta:g}, L={level:g}: scaled response '
                  f'{row["scaled_candidate_max_response"]:.8f}; refinement '
                  f'{row["refinement_relative_change"]:.2g}',flush=True)
    return {
        'status':'Numerical diagnostics only; not used as proof or as a global optimization certificate.',
        'meaning':'The theorem predicts scaled worst response tends to 1 for each fixed positive cutoff.',
        'rows':rows,
    }


def source_manifest(repo):
    if not repo.is_dir():
        return {'status':'Source checkout unavailable; existing provenance should be retained.'}
    commit = subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()
    entries = []
    for relative in SOURCE_PATHS:
        path = repo/relative
        if not path.is_file():
            continue
        blob = subprocess.check_output(['git','rev-parse',f'{commit}:{relative}'],cwd=repo,text=True).strip()
        entries.append({'path':relative,'git_blob_sha':blob,
                        'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
                        'size_bytes':path.stat().st_size,
                        'url':f'https://github.com/VladimirReshetnikov/ProveIt/blob/{commit}/{relative}'})
    return {'repository':'VladimirReshetnikov/ProveIt','commit':commit,
            'task_assumption':'All catalogued claims are accepted as premises, as instructed by the user.',
            'sources':entries}


def write_json(path,value):
    path.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n',encoding='utf-8')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir',type=Path,default=Path(__file__).resolve().parents[1]/'verification'/'tensor')
    parser.add_argument('--repo',type=Path,default=DEFAULT_REPO)
    parser.add_argument('--quick',action='store_true',help='Use a smaller numerical diagnostic set.')
    parser.add_argument('--skip-diagnostics',action='store_true')
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True,exist_ok=True)
    exact = exact_checks()
    write_json(args.output_dir/'exact_checks.json',exact)
    print(f'Exact checks passed: {sum(isinstance(v,dict) for v in exact.values())} records; '
          'rank-cap and dimension-cap areas verified.',flush=True)
    write_json(args.output_dir/'area_checks.json',area_checks())
    print(f'Independent area quadratures passed; coefficient = {CONSTANT:.15g}.',flush=True)
    print(f'Dimension-cap area quadrature passed; coefficient = {DIMENSION_CONSTANT:.15g}.',flush=True)
    if not args.skip_diagnostics:
        write_json(args.output_dir/'numerical_diagnostics.json',numerical_diagnostics(args.quick))
    provenance = source_manifest(args.repo)
    if 'commit' in provenance:
        write_json(args.output_dir/'source_manifest.json',provenance)
    write_json(args.output_dir/'runtime_versions.json',{
        'python':platform.python_version(),'numpy':np.__version__,
        'scipy':scipy.__version__,'sympy':sp.__version__,
        'command':sys.argv,
    })
    print('Verification complete.',flush=True)


if __name__ == '__main__':
    main()
