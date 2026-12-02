#!/usr/bin/env python3
"""Reproducible numerical evidence for the disordered allocation theorem.

This computes finite quadratures and scanned lower envelopes. It does not
certify the imported tree theorems, asymptotic limits, or global optimization.
Run from any directory: python3 checks/verify_allocation.py
Requires Python 3, NumPy, SciPy, Matplotlib. Output is adjacent to this script.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import scipy
from scipy.integrate import quad, simpson
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq
from scipy.special import gamma, log_ndtr, ndtr, roots_hermitenorm

HERE = Path(__file__).resolve().parent
FIGURES = HERE.parent / "figures"
FIGURES.mkdir(parents=True, exist_ok=True)
E0 = 0.75


class GaussianExperiment:
    def __init__(self, order: int):
        self.z, self.w = roots_hermitenorm(order)
        self.w = self.w / math.sqrt(2 * math.pi)

    def error_amplitude(self, amplitude):
        """E[1-Phi(Z+a)^3], evaluated without catastrophic subtraction."""
        a = np.asarray(amplitude, dtype=float)
        x = a[..., None] + self.z
        out = (-np.expm1(3 * log_ndtr(x))) @ self.w
        return float(out) if out.ndim == 0 else out

    def derivative_amplitude(self, amplitude):
        a = np.asarray(amplitude, dtype=float)
        x = a[..., None] + self.z
        out = (-3 * np.exp(-x*x/2) / math.sqrt(2*math.pi) * ndtr(x)**2) @ self.w
        return float(out) if out.ndim == 0 else out

    def error(self, t):
        return self.error_amplitude(np.sqrt(4*np.asarray(t)/3))

    def envelope(self, log_s: float, scan: int = 65):
        """Scan every derivative sign change, refine, compare all candidates.

        No convexity of the error profile is assumed. The grid is numerical,
        not an interval-arithmetic certificate. A second grid audits samples.
        """
        s = math.exp(log_s)
        trial_t = max(1.0, 3*math.log1p(s))
        trial_value = trial_t + s*self.error(trial_t)
        t_upper = min(s*E0, trial_value)
        # |d e/da| <= 3/sqrt(2pi); no stationary minimum beyond this bound.
        amplitude_upper = min(math.sqrt(4*t_upper/3), 2*s/math.sqrt(2*math.pi))
        grid = np.linspace(0.0, 1.0, scan)
        amplitude = amplitude_upper*grid
        # Divide by s to keep both tiny and large s stable.
        derivatives = 1.5*amplitude/s + self.derivative_amplitude(amplitude)
        candidates = [0.0, 1.0]
        for j in range(scan-1):
            if derivatives[j] < 0 < derivatives[j+1]:
                root = brentq(
                    lambda u: 1.5*amplitude_upper*u/s
                    + self.derivative_amplitude(amplitude_upper*u),
                    grid[j], grid[j+1], xtol=2e-14, rtol=2e-14,
                )
                candidates.append(root)
        best = None
        for u in candidates:
            a = amplitude_upper*u
            t = 0.75*a*a
            e = self.error_amplitude(a)
            h = t+s*e
            if best is None or h < best[0]:
                best = (h, t, e)
        return best


def main():
    model = GaussianExperiment(160)
    independent = GaussianExperiment(240)
    audit_t = np.r_[0.0, np.geomspace(1e-8, 280, 121)]
    e160, e240 = model.error(audit_t), independent.error(audit_t)
    gh_rel = float(np.max(np.abs(e160-e240)/np.maximum(e240, 1e-100)))
    gh_abs = float(np.max(np.abs(e160-e240)))
    assert gh_rel < 2e-7, (gh_rel, gh_abs)
    assert abs(model.error(0)-E0) < 2e-14
    # A union bound and one-event lower bound, independent of quadrature.
    single = ndtr(-np.sqrt(2*audit_t/3))
    assert np.all(e160+2e-13 >= single)
    assert np.all(e160 <= 3*single+2e-13)
    assert np.all(np.diff(e160) < 0)

    v = np.linspace(-50.0, 66.0, 2321)
    envelope = np.asarray([model.envelope(float(x)) for x in v])
    h, t, e = envelope.T
    interpolate_t = PchipInterpolator(v, t)
    interpolate_h = PchipInterpolator(v, h)
    interpolate_log_error = PchipInterpolator(v, np.log(e))
    # The much coarser grid includes arbitrary intermediate points.
    grid_audit = []
    for x in np.linspace(-35.13, 63.27, 49):
        coarse = model.envelope(float(x), scan=33)
        fine = independent.envelope(float(x), scan=129)
        rel = abs(coarse[0]-fine[0])/max(fine[0], 1e-100)
        grid_audit.append(rel)
    assert max(grid_audit) < 2e-7
    # Finite-grid constraints on the lower envelope.
    assert np.all(h >= 0)
    assert np.all(h <= np.exp(v)*E0*(1+2e-13))
    assert np.all(np.diff(h) >= -2e-13)
    identity_relative = float(np.max(np.abs(h-(t+np.exp(v)*e))/np.maximum(h,1e-100)))

    nu_low = 0.5
    i_nu = float(simpson(h*np.exp((nu_low-1)*v), x=v))
    # Check by an independent adaptive quadrature of the interpolant.
    i_quad = float(quad(lambda x: float(interpolate_h(x))*math.exp((nu_low-1)*x),
                        -50,66,epsabs=1e-7,epsrel=1e-7,limit=400)[0])
    assert abs(i_quad-i_nu)/i_quad < 2e-6

    nu_values = [0.5, 1.0, 2.0]
    curves = {}
    fixed_curves = {}
    log_lambdas = np.linspace(1.0,60.0,80)
    log_z = np.linspace(0.0,24.0,80)
    # Fixed-budget integral: common t grid, with exactly the same stable e(t).
    vfixed = np.linspace(-50.0,math.log(400.0),5001)
    tfixed = np.exp(vfixed)
    efixed = model.error(tfixed)
    maximum_duality_residual = 0.0
    for nu in nu_values:
        a = 2/float(gamma(nu/2))
        if nu < 1:
            leading = nu*(a*i_nu)**(1/nu)*(1-nu)**((1-nu)/nu)
        elif nu == 1:
            leading = 3*a/2
        else:
            leading = 3*float(gamma((nu-1)/2)/gamma(nu/2))
        rows = []
        for ll in log_lambdas:
            # This includes the lambda-dependent low-information boundary layer.
            u = np.linspace(-ll-50.0, 3.0, 7001)
            y = np.exp(u)
            tv = np.maximum(0.0,interpolate_t(ll+u))
            ev = model.error(tv)
            density_du = a*np.exp(nu*u-y*y)
            mean_error = float(simpson(ev*density_du,x=u))
            mean_cost = float(simpson(tv*np.exp(-u)*density_du,x=u))
            H = float(simpson(interpolate_h(ll+u)*np.exp(-u)*density_du,x=u))
            dual_residual = abs(H-(mean_cost+math.exp(ll)*mean_error))/max(H,1e-100)
            maximum_duality_residual = max(maximum_duality_residual,dual_residual)
            L = math.log(1/mean_error)
            if nu<1:
                asymptotic = leading*mean_error**(-(1-nu)/nu)
            elif nu==1:
                asymptotic = leading*L*L
            else:
                asymptotic = leading*L
            rows.append(dict(log_lambda=float(ll),error=mean_error,cost=mean_cost,
                             leading_cost=asymptotic,ratio=mean_cost/asymptotic))
        curves[str(nu)] = dict(nu=nu,density_coefficient=a,leading_coefficient=leading,rows=rows)
        fixed_constant = a*float(simpson(efixed*np.exp(nu*vfixed),x=vfixed))
        fixed_rows = []
        for lz in log_z:
            integral = float(simpson(efixed*np.exp(nu*vfixed-np.exp(2*(vfixed-lz))),x=vfixed))
            error = a*math.exp(-nu*lz)*integral
            fixed_rows.append(dict(budget=float(math.exp(lz)),error=error,
                                   scaled_ratio=error*math.exp(nu*lz)/fixed_constant))
        fixed_curves[str(nu)] = dict(nu=nu,tail_constant=fixed_constant,rows=fixed_rows)
    assert maximum_duality_residual < 2e-5
    for value in curves.values():
        rr=value['rows']
        assert all(rr[j]['cost']<rr[j+1]['cost'] for j in range(len(rr)-1))
        assert all(rr[j]['error']>rr[j+1]['error'] for j in range(len(rr)-1))
    for value in fixed_curves.values():
        assert abs(value['rows'][-1]['scaled_ratio']-1)<2e-6

    # Critical-window theorem: nu=1+eta/L, target error exp(-L), c=1.
    # Here the log-error interpolant avoids thousands of repeated Gaussian
    # integrations; the already-audited pointwise envelope is unchanged.
    def crossover_limit(eta):
        if abs(eta)<1e-5:
            F=0.5-eta/6+eta*eta/24-eta**3/120
        else:
            F=(eta+math.expm1(-eta))/(eta*eta)
        return 6/math.sqrt(math.pi)*F

    def integrate_policy(nu,ll):
        u=np.linspace(-ll-50.0,3.0,4501)
        y=np.exp(u)
        info=ll+u
        tv=np.maximum(0.0,interpolate_t(info))
        ev=np.exp(interpolate_log_error(info))
        density_du=(2/float(gamma(nu/2)))*np.exp(nu*u-y*y)
        er=float(simpson(ev*density_du,x=u))
        co=float(simpson(tv*np.exp(-u)*density_du,x=u))
        return er,co

    crossover={}
    crossover_error_residual=0.0
    eta_values=np.linspace(-4.0,4.0,41)
    for L in [10.0,25.0,50.0]:
        rows=[]
        for eta in eta_values:
            nu=1+eta/L
            ll=brentq(lambda z:math.log(integrate_policy(nu,z)[0])+L,
                      L-10,L+10,xtol=1e-10,rtol=1e-13)
            er,co=integrate_policy(nu,ll)
            residual=abs(math.log(er)+L)
            crossover_error_residual=max(crossover_error_residual,residual)
            limit=crossover_limit(float(eta))
            rows.append(dict(eta=float(eta),nu=float(nu),log_lambda=float(ll),
                             error=er,cost=co,scaled_cost=co/(L*L),
                             limiting_scaled_cost=limit,ratio=co/(L*L*limit)))
        crossover[str(int(L))]=dict(L=L,target_error=math.exp(-L),rows=rows)
    assert crossover_error_residual<2e-8

    summary = {
        "status":"All listed numerical checks passed; these are not mathematical proof certificates.",
        "parameters":{"c":1.0,"nu":[0.5,1.0,2.0],"quadrature_order":160,
                      "independent_quadrature_order":240,"envelope_grid_points":len(v),
                      "log_s_interval":[-50,66],"environment_log_grid_points":7001},
        "versions":{"numpy":np.__version__,"scipy":scipy.__version__,"matplotlib":matplotlib.__version__},
        "checks":{"gauss_hermite_max_relative_difference":gh_rel,
                  "gauss_hermite_max_absolute_difference":gh_abs,
                  "envelope_scan_max_relative_difference":max(grid_audit),
                  "pointwise_duality_identity_max_relative_residual":identity_relative,
                  "integrated_duality_identity_max_relative_residual":maximum_duality_residual,
                  "mellin_simpson_vs_quad_relative_difference":abs(i_quad-i_nu)/i_quad,
                  "crossover_log_error_target_max_residual":crossover_error_residual,
                  "Mellin_I_0.5":i_nu},
        "check_tolerances":{"quadrature_relative_difference":2e-7,
                            "envelope_scan_relative_difference":2e-7,
                            "integrated_duality_relative_residual":2e-5,
                            "mellin_integration_relative_difference":2e-6,
                            "crossover_log_error_target_residual":2e-8,
                            "fixed_budget_final_ratio_distance_from_one":2e-6},
        "limit_ratios_at_largest_lambda":{k:v['rows'][-1]['ratio'] for k,v in curves.items()},
        "adaptive":curves,"fixed_budget":fixed_curves,"critical_crossover":crossover,
        "limitations":["Finite Gauss-Hermite quadrature and finite global scans, not interval certificates.",
                        "Plots concern the limiting Gaussian/Gamma experiment, not finite-epsilon tree simulations.",
                        "No numerical check establishes the imported tree theorem or the asymptotic limits."]
    }
    (HERE/'numerical_results.json').write_text(json.dumps(summary,indent=2)+'\n')

    plt.rcParams.update({"font.size":10,"axes.titlesize":11,"axes.labelsize":10,
                         "legend.fontsize":9,"figure.dpi":160,"savefig.dpi":200,
                         "axes.spines.top":False,"axes.spines.right":False,
                         "pdf.fonttype":42,"ps.fonttype":42})
    palette={"0.5":"#007991","1.0":"#c65d21","2.0":"#5c469c"}
    fig,axs=plt.subplots(1,2,figsize=(11.5,4.4),layout='constrained')
    for key,curve in curves.items():
        rows=curve['rows']; er=np.array([r['error'] for r in rows]); co=np.array([r['cost'] for r in rows])
        show=(er>=1e-14)&(er<=0.15)
        axs[0].loglog(er[show],co[show],color=palette[key],label=rf'$\nu={curve["nu"]:g}$, optimal')
        axs[0].loglog(er[show],np.array([r['leading_cost'] for r in rows])[show],
                      '--',color=palette[key],alpha=.6,lw=1.2)
        axs[1].semilogx(er[show],np.array([r['ratio'] for r in rows])[show],
                       color=palette[key],label=rf'$\nu={curve["nu"]:g}$')
    axs[0].invert_xaxis();axs[1].invert_xaxis()
    axs[0].set(xlabel=r'Allowed mean error $\delta$',ylabel='Mean normalized budget',
               title='Three cost regimes ($c=1$)')
    axs[0].legend(loc='upper left')
    axs[0].text(.34,.95,'Dashed: leading asymptotic formula',transform=axs[0].transAxes,fontsize=8,color='#444444')
    axs[1].axhline(1,color='#777777',ls=':',lw=1)
    axs[1].set(xlabel=r'Allowed mean error $\delta$',ylabel='Computed cost / leading formula',
               title='Convergence to the sharp constants')
    axs[1].legend()
    for ax in axs: ax.grid(True,which='major',alpha=.15)
    fig.savefig(FIGURES/'allocation_scaling.pdf');fig.savefig(FIGURES/'allocation_scaling.png');plt.close(fig)

    fig,axs=plt.subplots(1,2,figsize=(11.5,4.2),layout='constrained')
    for key,curve in fixed_curves.items():
        rows=curve['rows']
        axs[0].semilogx([r['budget'] for r in rows],[r['scaled_ratio'] for r in rows],
                       color=palette[key],label=rf'$\nu={curve["nu"]:g}$')
    axs[0].axhline(1,color='#777777',ls=':',lw=1)
    axs[0].set(xlabel='Fixed normalized budget $z$',ylabel=r'$z^\nu F(z)/D_\nu$',
               title='Fixed allocation retains a power-law error')
    axs[0].legend();axs[0].grid(True,alpha=.15)
    show=(v>=-8)&(v<=12)
    axs[1].semilogx(np.exp(v[show]),t[show]/np.exp(v[show]),color='#007991',lw=2)
    axs[1].set(xlabel=r'Scaled environmental information $s=\lambda y$',
               ylabel=r'Allocated budget divided by $\lambda$: $t_s/s$',
               title='The optimal pointwise allocation profile')
    axs[1].grid(True,alpha=.15)
    fig.savefig(FIGURES/'fixed_budget_and_policy.pdf');fig.savefig(FIGURES/'fixed_budget_and_policy.png');plt.close(fig)

    fig,axs=plt.subplots(1,2,figsize=(11.5,4.3),layout=None)
    dense_eta=np.linspace(-2,2,401)
    axs[0].plot(dense_eta,[crossover_limit(float(z)) for z in dense_eta],
                color='#202020',lw=2,label='Limiting crossover')
    for key,color in zip(['10','25','50'],['#007991','#c65d21','#5c469c']):
        rows=[r for r in crossover[key]['rows'] if abs(r['eta'])<=2]
        axs[0].plot([r['eta'] for r in rows],[r['scaled_cost'] for r in rows],
                    '--',color=color,label=f'L={key}')
        axs[1].plot([r['eta'] for r in rows],[r['ratio'] for r in rows],
                    color=color,label=f'L={key}')
    axs[0].set(xlabel=r'Critical-window coordinate $\eta=(\nu-1)L$',
               ylabel=r'Cost divided by $L^2$',title=r'Central crossover at $\nu=1$ ($c=1$)')
    axs[1].set(xlabel=r'Critical-window coordinate $\eta=(\nu-1)L$',
               ylabel='Computed value / limiting crossover',title=r'Finite-$L$ correction, $L=\log(1/\delta)$')
    axs[1].axhline(1,color='#777777',ls=':',lw=1)
    for ax in axs:ax.grid(True,alpha=.15);ax.legend()
    fig.subplots_adjust(left=.08,right=.985,bottom=.19,top=.88,wspace=.32)
    fig.savefig(FIGURES/'critical_crossover.pdf');fig.savefig(FIGURES/'critical_crossover.png');plt.close(fig)
    print(json.dumps({"status":"passed","Mellin_I_0.5":i_nu,
                      "quadrature_relative_difference":gh_rel,
                      "duality_relative_residual":maximum_duality_residual,
                      "crossover_log_error_target_residual":crossover_error_residual,
                      "limit_ratios":summary['limit_ratios_at_largest_lambda']},indent=2))


if __name__=='__main__':
    main()
