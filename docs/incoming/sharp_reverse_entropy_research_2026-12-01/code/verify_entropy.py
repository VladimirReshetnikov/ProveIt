#!/usr/bin/env python3
"""Exact finite algebra checks and numerical illustrations for the research note.

The exact checks validate identities used in the proof. The numerical quadrature
is an illustration, not a proof of the asymptotic theorem or a certified interval
calculation. No repository premise is verified by this script.
"""
from __future__ import annotations

import argparse
import csv
import itertools
import json
import math
from pathlib import Path

import numpy as np
import scipy
from scipy.integrate import quad
from scipy.special import digamma, gammaln, logsumexp
import sympy as sp


ROOT = Path(__file__).resolve().parents[1]


def exact_checks() -> dict:
    d, r = sp.symbols('d r', positive=True)
    chi = lambda j: sp.prod(d + 2 * k for k in range(j))
    H = r**2 - 2 * (d + 2) * r + d * (d + 2)
    expectation = lambda p: sp.expand(sum(c * chi(j[0]) for j, c in sp.Poly(p, r).terms()))
    assert sp.simplify(expectation(H)) == 0
    assert sp.simplify(expectation(H**2) - 8*d*(d+2)) == 0

    moments = [sp.Integer(1)]
    for k in range(1, 9):
        moments.append(sp.expand(sum(
            sp.binomial(k-1, j-1) * (0 if j == 1 else sp.factorial(j-1)) * moments[k-j]
            for j in range(1, k+1))))
    assert moments[4] == 9 and moments[8] == 14833

    tensor_checks = []
    for dim in range(1, 9):
        def p(a,b,c,e):
            return int(a==b)*int(c==e)+int(a==c)*int(b==e)+int(a==e)*int(b==c)
        norm_sq = sum(p(*idx)**2 for idx in itertools.product(range(dim), repeat=4))
        trace = sum(p(a,a,b,b) for a in range(dim) for b in range(dim))
        assert norm_sq == 3*dim*(dim+2)
        assert trace == dim*(dim+2)
        tensor_checks.append({'dimension':dim,'sym_delta_norm_squared':norm_sq,
                              'haar_A_norm_squared':str(sp.Rational(norm_sq,(dim+2)**2)),
                              'sharp_coefficient':str(sp.Rational(9,2*(dim+2)))})

    c = sp.sqrt(2)/2
    rotations = [sp.eye(2), sp.Matrix([[c,-c],[c,c]])]
    paired = rotations + [-o for o in rotations]
    for idx in itertools.product(range(2), repeat=3):
        third = sum(sp.prod(o[a,j] for a in idx) for o in paired for j in range(2))
        assert sp.simplify(third) == 0
    block_norm = sp.Integer(0)
    for a,b,c_,e in itertools.product(range(2),repeat=4):
        avg = sp.simplify(sum(o[a,j]*o[b,j]*o[c_,j]*o[e,j]
                             for o in rotations for j in range(2))/2)
        target = sp.Rational(int(a==b)*int(c_==e)+int(a==c_)*int(b==e)+int(a==e)*int(b==c_),4)
        assert sp.simplify(avg-target) == 0
        block_norm += (sp.Rational(6,4)*avg)**2
    coefficient = sp.simplify(sp.Rational(2,2)*block_norm/sp.Integer(48)*16)
    assert coefficient == sp.Rational(9,8)

    # A deliberately nonuniform finite orientation list still obeys the tensor
    # projection lower bound; this checks the normalization independently.
    o = sp.Matrix([[sp.Rational(3,5),-sp.Rational(4,5)],
                   [sp.Rational(4,5),sp.Rational(3,5)]])
    deviation_sq = sp.Integer(0)
    nonuniform_norm = sp.Integer(0)
    for idx in itertools.product(range(2),repeat=4):
        avg = sp.simplify(sum(sp.prod(q[a,j] for a in idx)
                            for q in [sp.eye(2),o] for j in range(2))/2)
        a,b,c_,e = idx
        target=sp.Rational(int(a==b)*int(c_==e)+int(a==c_)*int(b==e)+int(a==e)*int(b==c_),4)
        nonuniform_norm += avg**2
        deviation_sq += (avg-target)**2
    assert sp.simplify(nonuniform_norm-sp.Rational(3,2)-deviation_sq)==0

    return {'status':'passed',
            'scope':'Exact algebra only; does not prove the analytic theorem or imported premise.',
            'radial_hermite_mean':str(expectation(H)),
            'radial_hermite_variance':str(sp.factor(expectation(H**2))),
            'centered_exponential_moments_0_to_8':[str(x) for x in moments],
            'tensor_checks':tensor_checks,
            'two_dimensional_four_summand_block':{
                'rotations_degrees':[0,45,180,225],
                'third_cumulants':'all zero',
                'fourth_tensor':'6/4 times sym_delta/4',
                'scaled_entropy_log_gap_coefficient':str(coefficient)},
            'nonuniform_rotation_tensor_excess':str(sp.factor(deviation_sq))}


def balanced_log_density(z: float, k: int, logcoeff: np.ndarray, powers: np.ndarray) -> float:
    """Density of (Gamma(k,1)-Gamma(k,1))/sqrt(2k), using a finite polynomial."""
    x = math.sqrt(2*k) * abs(z)
    if x == 0:
        return .5*math.log(2*k) + gammaln(k-.5)-math.log(2)-.5*math.log(math.pi)-gammaln(k)
    return (.5*math.log(2*k)-x-k*math.log(2)-gammaln(k)
            +float(logsumexp(logcoeff+powers*math.log(x))))


def numerical_checks() -> list[dict]:
    rows=[]
    hg=.5*math.log(2*math.pi*math.e)
    C=2*math.pi/math.e
    for k in [1,2,3,4,8,16,32,64,128]:
        m=2*k
        j=np.arange(k,dtype=float)
        logcoeff=gammaln(k+j)-gammaln(j+1)-gammaln(k-j)-j*math.log(2)
        powers=k-1-j
        def integrand(z, which):
            logf=balanced_log_density(z,k,logcoeff,powers)
            if logf < -740:
                return 0.0
            f=math.exp(logf)
            if which=='mass': return 2*f
            if which=='var': return 2*z*z*f
            if which=='entropy': return -2*f*logf
            return 2*f*(logf+.5*z*z+.5*math.log(2*math.pi))
        vals={}
        for which in ['mass','var','entropy','kl']:
            vals[which], vals[which+'_estimated_error']=quad(
                lambda z:integrand(z,which),0,np.inf,epsabs=2e-12,epsrel=2e-11,limit=350)
        assert abs(vals['mass']-1)<2e-9
        assert abs(vals['var']-1)<2e-8
        assert abs((hg-vals['entropy'])-vals['kl'])<2e-9
        gamma_h=m+gammaln(m)+(1-m)*digamma(m)
        gamma_kl=.5*math.log(2*math.pi*math.e*m)-gamma_h
        row={'m':m,'balanced_log_gap':2*vals['kl'],
             'balanced_scaled_gap_m2':2*vals['kl']*m*m,
             'balanced_ratio':C*math.exp(-2*vals['kl']),
             'same_sign_log_gap':2*gamma_kl,
             'same_sign_scaled_gap_m':2*gamma_kl*m,
             **{key:float(value) for key,value in vals.items()}}
        rows.append(row)
    assert abs(rows[0]['balanced_ratio']-2)<2e-9
    assert abs(rows[-1]['balanced_scaled_gap_m2']-1.5)<.04
    return rows


def plot(rows: list[dict]) -> None:
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,
                         'axes.spines.top':False,'axes.spines.right':False})
    fig,ax=plt.subplots(1,2,figsize=(9.2,3.6))
    m=np.array([r['m'] for r in rows])
    ax[0].loglog(m,[r['balanced_log_gap'] for r in rows],'o-',color='#126b78',label='Balanced signs')
    ax[0].loglog(m,[r['same_sign_log_gap'] for r in rows],'s-',color='#bc6c25',label='Same sign')
    ax[0].loglog(m,1.5/m**2,'--',color='#6b7280',label=r'$3/(2m^2)$')
    ax[0].set(xlabel='Number of exponential summands m',ylabel=r'$\log((2\pi/e)/R)$',title='Canceling skewness changes the rate')
    ax[0].legend(frameon=False,fontsize=8)
    ax[1].semilogx(m,[r['balanced_scaled_gap_m2'] for r in rows],'o-',color='#126b78')
    ax[1].axhline(1.5,color='#6b7280',linestyle='--',label=r'Limit $3/2$')
    ax[1].set(xlabel='Number of summands m',ylabel=r'$m^2\log((2\pi/e)/R)$',title='The sharp scalar coefficient')
    ax[1].legend(frameon=False,fontsize=8)
    for a in ax:
        a.grid(alpha=.15)
    fig.tight_layout(pad=1.2)
    for ext in ['pdf','png']:
        fig.savefig(ROOT/'figures'/f'entropy_gap.{ext}',dpi=180,bbox_inches='tight')
    plt.close(fig)


def main() -> None:
    parser=argparse.ArgumentParser()
    parser.add_argument('--skip-plot',action='store_true')
    args=parser.parse_args()
    (ROOT/'results').mkdir(exist_ok=True)
    (ROOT/'figures').mkdir(exist_ok=True)
    exact=exact_checks()
    rows=numerical_checks()
    result={'exact':exact,'numerical':{
        'status':'passed','scope':'Floating point illustrations, not rigorous interval certificates.',
        'scipy_version':scipy.__version__,'sympy_version':sp.__version__,'rows':rows}}
    (ROOT/'results'/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
    with (ROOT/'results'/'entropy_values.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]));writer.writeheader();writer.writerows(rows)
    if not args.skip_plot:
        plot(rows)
    print(json.dumps({'exact_checks':'passed','numerical_rows':len(rows),
                      'last_m':rows[-1]['m'],
                      'last_scaled_gap':rows[-1]['balanced_scaled_gap_m2'],
                      'limit':1.5},indent=2))


if __name__=='__main__':
    main()
