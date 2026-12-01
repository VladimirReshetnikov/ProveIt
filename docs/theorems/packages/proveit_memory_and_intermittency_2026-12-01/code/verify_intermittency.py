#!/usr/bin/env python3
"""Reproduce constants, analytic cross-checks, and figures.

These numerical checks do not prove the probability theorems.  The paper
contains the proofs.  No sampling of a truncated random series is used
to infer a tail exponent.
"""
from pathlib import Path
from math import comb, exp, log, expm1
from fractions import Fraction
import json
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq, minimize_scalar

ROOT = Path(__file__).resolve().parents[1]


def kappa(a):
    h = -log(a)
    if h <= 1:
        return None
    return brentq(lambda x: -expm1(-h*x)-x, 1e-10, 1-1e-12,
                  xtol=5e-15)


def tau(a, q):
    return np.minimum(q, -np.expm1(np.log(a)*q))


def poisson_rate(r):
    return 1. if r == 0 else 1-r+r*log(r)


def rate(a, x):
    h=-log(a)
    kap=kappa(a)
    if h < 1:
        raise ValueError("This rate formula is for h >= 1.")
    if kap is None:
        return poisson_rate(x)
    split=h*(1-kap)
    return poisson_rate(x/h) if x <= split else kap*(1-x)


def resolvent_formula(r,c,t):
    alpha=1-r
    if abs(c-alpha)<1e-13:
        middle=r*t*exp(-c*t)
    else:
        middle=r*(exp(-alpha*t)-exp(-c*t))/(c-alpha)
    return exp(-c*t)+middle+r/alpha*exp(-alpha*t)


def main():
    rows=[]
    max_root_error=0.
    for k in range(1,21):
        a_frac=Fraction(comb(2*k,k),4**k)
        # Exact Vandermonde identity, independent of the root calculation.
        assert sum(comb(k,j)**2 for j in range(k+1)) == comb(2*k,k)
        a=float(a_frac); h=-log(a); kap=kappa(a)
        row={"divisors_per_product":k,"a_exact":str(a_frac),"a":a,"h":h,
             "typical_collision_exponent":min(h,1.),"annealed_first_moment_exponent":1-a,
             "kappa":kap,"linear_branch_start":h*(1-kap) if kap else None}
        if kap:
            residual=abs(1-kap-a**kap)
            max_root_error=max(max_root_error,residual)
            assert residual<1e-13
            assert h*(1-kap)<1
        rows.append(row)
    # The Laplace/Poisson resolvent is checked against direct quadrature.
    resolvent_errors=[]
    for r,c,t in [(0.3,0.7,2.),(.4,.6,5.),(.65,.3,3.),(.2,1.,7.),(.9,1.,10.)]:
        numeric=exp(-c*t)+quad(lambda s:r*exp(-(1-r)*s-c*(t-s)),0,t,
                              epsabs=1e-13)[0]+r/(1-r)*exp(-(1-r)*t)
        error=abs(numeric-resolvent_formula(r,c,t))
        assert error<1e-12
        resolvent_errors.append(error)
    # Verify the piecewise rate against the Legendre optimization.
    legendre_errors=[]
    for k in [3,4,5,10]:
        a=rows[k-1]["a"]; kap=rows[k-1]["kappa"]
        for x in np.linspace(.03,.97,41):
            upper=max(20.,log((-log(a))/x)/(-log(a))+2.)
            obj=lambda q: float(tau(a,q))-q*x
            opt=minimize_scalar(lambda q:-obj(q),bounds=(kap,upper),method="bounded",
                                options={"xatol":1e-13})
            sup=max(obj(0.),obj(kap),-opt.fun)
            error=abs(rate(a,float(x))-sup)
            assert error<1e-10
            legendre_errors.append(error)
        # Joining values and slopes at x*=h(1-kappa).
        h=-log(a); star=h*(1-kap)
        assert abs(poisson_rate(star/h)-kap*(1-star))<1e-13
        assert abs(log(star/h)/h+kap)<1e-13
        # Under kappa tilting, the exponential rate is 1-kappa.
        assert abs(a**kap/(1-kap)-1)<1e-13
        assert 1/(1-kap)-h>0
    result={"scope":"Deterministic formula checks and numerical constants; not a substitute for proofs.",
            "tables":rows,"maximum_root_residual":max_root_error,
            "maximum_legendre_error":max(legendre_errors),
            "maximum_resolvent_error":max(resolvent_errors),
            "exact_vandermonde_checks":20,"status":"PASS"}
    (ROOT/"results").mkdir(exist_ok=True)
    (ROOT/"results/intermittency_checks.json").write_text(json.dumps(result,indent=2)+"\n")
    csv="k,a_exact,a,h,kappa,x_star,typical_exponent,averaged_exponent\n"
    for r in rows:
        csv+=",".join(str(r[z]) if r[z] is not None else "" for z in
                     ["divisors_per_product","a_exact","a","h","kappa","linear_branch_start",
                      "typical_collision_exponent","annealed_first_moment_exponent"])+"\n"
    (ROOT/"results/divisor_constants.csv").write_text(csv)
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.family":"DejaVu Sans","font.size":10,
                         "axes.spines.top":False,"axes.spines.right":False})
    fig,axes=plt.subplots(1,2,figsize=(10.4,3.8),constrained_layout=True)
    q=np.linspace(0,2,501)
    palette=["#136f63","#d18a24","#713e83","#267aaf"]
    for k,color in zip([1,2,3,5],palette):
        a=rows[k-1]["a"]
        axes[0].plot(q,tau(a,q),label=f"k = {k}",color=color,lw=2)
        kap=kappa(a)
        if kap:
            axes[0].scatter([kap],[kap],color=color,s=22,zorder=3)
    axes[0].plot(q,q,"--",lw=1,color="#999999",label="Linear saturation branch")
    axes[0].set(xlabel="Moment order q",ylabel=r"Collision exponent $\tau_k(q)$",
                title="Exact moment spectrum",ylim=(0,1.05),xlim=(0,2))
    axes[0].legend(frameon=False,fontsize=8)
    x=np.linspace(0,1,501)
    for k,color in zip([3,5],[palette[2],palette[3]]):
        a=rows[k-1]["a"]; kap=kappa(a); star=(-log(a))*(1-kap)
        axes[1].plot(x,[rate(a,float(z)) for z in x],color=color,lw=2,label=f"k = {k}")
        axes[1].scatter([star],[rate(a,star)],color=color,s=25,zorder=3)
        axes[1].plot([star,1],[rate(a,star),0],color=color,lw=4,alpha=.32)
    axes[1].set(xlabel=r"Observed exponent $x=-\log F(t)/t$",
                ylabel=r"Deviation rate $J_k(x)$",title="Poisson branch meets a linear branch",
                xlim=(0,1),ylim=(0,1.02))
    axes[1].legend(frameon=False)
    for ax in axes: ax.grid(alpha=.15)
    (ROOT/"figures").mkdir(exist_ok=True)
    fig.savefig(ROOT/"figures/intermittency_phase_diagram.pdf")
    fig.savefig(ROOT/"figures/intermittency_phase_diagram.png",dpi=170)
    print(f"PASS: 20 exact Vandermonde identities; root residual <= {max_root_error:.3g}.")
    print(f"PASS: 164 Legendre optimizations; maximum discrepancy {max(legendre_errors):.3g}.")
    print("PASS: renewal resolvent, matching branches and exponential-tilt identities.")


if __name__ == "__main__":
    main()
