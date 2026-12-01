#!/usr/bin/env python3
"""Evaluate the theorem's explicit formulas and draw publication figures.

Usage:
    python3 code/numerics.py
    python3 code/numerics.py --output-dir /path/to/output

All curves are deterministic evaluations of theorem formulas. There is no
Monte Carlo simulation or empirical fitting. Numerical quadrature is used
only for the universal repeated-experiment success function.
"""

import argparse
import csv
import hashlib
import json
import math
import platform
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
import scipy
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ndtr


SQRT_2PI = math.sqrt(2*math.pi)
MU4 = 3/(2*math.sqrt(math.pi)) + 3*math.asin(1/3)/math.pi**1.5


def kappa(degree):
    d = float(degree)
    if d < 2:
        raise ValueError('The theorem assumes a fixed integer degree d>=2.')
    return (d-1)*(7*d+36*math.sqrt(d)+7)/(27*d*d)


def rho(alpha, initial_information=math.inf, degree=2):
    """Limit of sqrt(N)*m_N; b=lim sqrt(N)*m_0."""
    alpha, b = float(alpha), float(initial_information)
    if not (b > 0):
        raise ValueError('The nondegenerate theorem requires b>0.')
    # expm1 prevents loss of relative precision near alpha=0.
    integral_factor = 2.0 if alpha == 0 else -math.expm1(-2*alpha)/alpha
    initial_term = 0.0 if math.isinf(b) else math.exp(-2*alpha)/(b*b)
    return (initial_term + kappa(degree)*integral_factor)**-0.5


def success(signal, tolerance=2e-12):
    """A(T)=int phi(z) Phi(z+sqrt(4T/3))^3 dz, with error estimate."""
    signal = float(signal)
    if signal < 0:
        raise ValueError('The effective repeated-experiment signal is nonnegative.')
    shift = math.sqrt(4*signal/3)
    def integrand(z):
        return math.exp(-z*z/2)/SQRT_2PI * ndtr(z+shift)**3
    value, error = quad(integrand, -math.inf, math.inf,
                        epsabs=tolerance, epsrel=tolerance, limit=250)
    return float(value), float(error)


def success_threshold(target):
    if not 0.25 < target < 1:
        raise ValueError('The target must lie strictly between 1/4 and 1.')
    upper = 1.0
    while success(upper)[0] < target:
        upper *= 2
    root = brentq(lambda t: success(t)[0]-target, 0, upper,
                  xtol=2e-12, rtol=2e-14)
    return float(root)


def write_csv(path, rows):
    with path.open('w', newline='', encoding='utf-8') as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def make_figures(output):
    plt.rcParams.update({
        'font.family': 'serif', 'font.serif': ['DejaVu Serif'],
        'mathtext.fontset': 'stix', 'font.size': 11,
        'axes.titlesize': 13, 'axes.labelsize': 12,
        'legend.fontsize': 10, 'xtick.labelsize': 10, 'ytick.labelsize': 10,
        'axes.spines.top': False, 'axes.spines.right': False,
        'axes.linewidth': 0.7, 'pdf.fonttype': 42, 'ps.fonttype': 42,
    })
    colors = ['#075985', '#B45309', '#047857']
    alpha_grid = np.linspace(-4, 4, 481)
    fig, ax = plt.subplots(figsize=(6.8, 4.35))
    for b, color, style, label in [
            (math.inf, colors[0], '-', r'$b=\infty$'),
            (2.0, colors[1], '--', r'$b=2$'),
            (0.5, colors[2], '-.', r'$b=1/2$')]:
        ax.plot(alpha_grid, [rho(a,b,2) for a in alpha_grid],
                color=color, linestyle=style, linewidth=2.0, label=label)
    ax.axvline(0, color='#64748B', linewidth=0.8, alpha=0.75)
    ax.set(xlim=(-4,4), ylim=(0,None), xlabel=r'Window parameter $\alpha$',
           ylabel=r'Information amplitude $\rho_2(\alpha,b)$',
           title='Critical-window information amplitude')
    ax.grid(axis='y', color='#CBD5E1', linewidth=0.6, alpha=0.7)
    ax.legend(title=r'Initial information $b$', loc='upper left', frameon=False)
    fig.text(0.13, 0.035,
             r'$d=2$; theorem curves for $\sqrt{N}\,m_N\to\rho_2(\alpha,b)$.',
             fontsize=9, color='#475569')
    fig.subplots_adjust(left=0.13, bottom=0.18, right=0.98, top=0.90)
    for suffix in ('pdf','png'):
        fig.savefig(output/'figures'/f'scaling_amplitude.{suffix}', dpi=220)
    plt.close(fig)

    replication_grid = np.linspace(0,25,251)
    fig, ax = plt.subplots(figsize=(6.8,4.35))
    max_error = 0.0
    for a,color,style in [(-2,colors[1],'--'),(0,colors[0],'-'),(2,colors[2],'-.')]:
        amplitude = rho(a, math.inf, 2)
        values = []
        for u in replication_grid:
            value, error = success(u*amplitude)
            values.append(value)
            max_error = max(max_error,error)
        ax.plot(replication_grid, values, color=color, linestyle=style,
                linewidth=2, label=rf'$\alpha={a}$')
    ax.axhline(0.25, color='#64748B', linewidth=0.8, linestyle=':')
    ax.set(xlim=(0,25), ylim=(0.22,1.015),
           xlabel=r'Replicates per square-root depth $u=M/\sqrt{N}$',
           ylabel='Optimal success probability',
           title='Recovery from repeated tree observations')
    ax.set_yticks([.25,.5,.75,1.0])
    ax.grid(axis='y', color='#CBD5E1', linewidth=0.6, alpha=0.7)
    ax.legend(loc='lower right', frameon=False)
    fig.text(0.13,0.035,
             r'$d=2$, $b=\infty$; theorem curves $\mathcal{A}(u\rho_2(\alpha,\infty))$.',
             fontsize=9,color='#475569')
    fig.subplots_adjust(left=0.13,bottom=0.18,right=0.98,top=0.90)
    for suffix in ('pdf','png'):
        fig.savefig(output/'figures'/f'repetition_curve.{suffix}', dpi=220)
    plt.close(fig)
    return max_error


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir', type=Path,
                        default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    output = args.output_dir.resolve()
    for subdir in ('figures','tables','verification'):
        (output/subdir).mkdir(parents=True,exist_ok=True)

    constants = []
    for d in (2,3,4,10):
        amplitude = rho(0,math.inf,d)
        constants.append({
            'd':d, 'kappa_d':kappa(d), 'rho_d_0_infinity':amplitude,
            'expected_TV_times_N_quarter':math.sqrt(amplitude)/SQRT_2PI,
            'MAP_advantage_times_N_quarter':MU4*math.sqrt(amplitude)/math.sqrt(12),
            'mutual_information_nats_times_sqrt_N':amplitude/2,
        })
    thresholds = []
    max_target_residual = 0.0
    for target in (.50,.75,.90,.95,.99):
        signal = success_threshold(target)
        max_target_residual = max(max_target_residual,abs(success(signal)[0]-target))
        thresholds.append({
            'target_success':target, 'effective_signal_T':signal,
            'M_over_sqrt_N_d2_alpha_minus2':signal/rho(-2,math.inf,2),
            'M_over_sqrt_N_d2_alpha_0':signal/rho(0,math.inf,2),
            'M_over_sqrt_N_d2_alpha_2':signal/rho(2,math.inf,2),
        })
    write_csv(output/'tables'/'critical_constants.csv',constants)
    write_csv(output/'tables'/'replication_targets.csv',thresholds)
    tables = {
        'method':'Deterministic evaluation of theorem formulas; no simulation.',
        'mu4_exact':'3/(2*sqrt(pi))+3*asin(1/3)/pi^(3/2)',
        'mu4_numeric':MU4,
        'critical_constants':constants,
        'replication_targets':thresholds,
    }
    (output/'tables'/'numerics.json').write_text(
        json.dumps(tables,indent=2)+'\n',encoding='utf-8')

    plot_error = make_figures(output)
    check_grid = np.linspace(0,30,61)
    checks = [success(t) for t in check_grid]
    tighter = [success(t,1e-13)[0] for t in (0,.1,1,5,10,30)]
    ordinary = [success(t)[0] for t in (0,.1,1,5,10,30)]
    max_tolerance_difference = max(abs(x-y) for x,y in zip(tighter,ordinary))
    origin_error = abs(success(0)[0]-.25)
    monotonic = bool(np.all(np.diff([value for value,_ in checks])>0))
    rho_near_zero_error = max(abs(rho(a,math.inf,2)-rho(0,math.inf,2))
                             for a in (-1e-10,1e-10))
    independent_mu4, independent_mu4_error = quad(
        lambda z:4*z*math.exp(-z*z/2)/SQRT_2PI*ndtr(z)**3,
        -math.inf,math.inf,epsabs=1e-12,epsrel=1e-12,limit=250)
    mu4_error = abs(independent_mu4-MU4)
    if not (origin_error<1e-11 and monotonic and max_target_residual<1e-10
            and max_tolerance_difference<1e-10 and mu4_error<1e-10):
        raise AssertionError('Numerical validation failed.')
    report = {
        'method':'Deterministic quadrature and root finding, not simulation.',
        'versions':{'python':platform.python_version(),'numpy':np.__version__,
                    'scipy':scipy.__version__,'matplotlib':matplotlib.__version__},
        'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'A_zero_error':origin_error,
        'A_strictly_increasing_on_validation_grid':monotonic,
        'maximum_reported_quadrature_error':max(plot_error,max(err for _,err in checks)),
        'maximum_change_under_tighter_quadrature':max_tolerance_difference,
        'maximum_inverse_target_residual':max_target_residual,
        'rho_continuity_test_alpha_1e_minus10':rho_near_zero_error,
        'mu4_closed_form_vs_independent_quadrature':mu4_error,
        'mu4_independent_quadrature_error_estimate':independent_mu4_error,
        'all_checks_passed':True,
    }
    (output/'verification'/'numerics.json').write_text(
        json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'critical_constants':constants,
                      'replication_targets':thresholds,
                      'all_checks_passed':True},indent=2))


if __name__ == '__main__':
    main()
