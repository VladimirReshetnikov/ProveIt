#!/usr/bin/env python3
"""Numerical diagnostics and publication figures (not proof certificates).

The constants are separately certified by certify_constants.py. This file
checks the exact gamma-density identity on a two-band finite model and
computes the implicit continuum center. It does not simulate zeta zeros.
"""
from __future__ import annotations

import json
from pathlib import Path
import numpy as np
import mpmath as mp
from scipy.integrate import quad
from scipy.special import roots_laguerre, log_ndtr
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
DATA, FIGURES = ROOT/"data", ROOT/"figures"
DATA.mkdir(exist_ok=True)
FIGURES.mkdir(exist_ok=True)
mp.mp.dps = 50


def finite_model(n, beta, order=128):
    """Exact Q band laws Gamma(n,1), with M=2n, tau=1/2, d=1.

    The original rates are 1/2-lambda and 3/2-lambda, where
    lambda=beta/sqrt(2n). These are positive in every case tested.
    Quadrature, rather than sampling, evaluates the exact densities.
    """
    assert 0.5-beta/np.sqrt(2*n) > 0
    nodes, weights = roots_laguerre(order)
    rootv = np.sqrt(2*n)
    J = np.exp(0.5*np.log(2*np.pi)+beta*beta/2+log_ndtr(-beta))

    def ratios(y):
        h = rootv*y/2
        delta1, delta2 = -h-nodes, -h+nodes
        valid = (delta1 > -n) & (delta2 > -n)
        ans = np.zeros_like(nodes)
        logratio = ((n-1)*np.log1p(delta1[valid]/n)-delta1[valid]
                    +(n-1)*np.log1p(delta2[valid]/n)-delta2[valid])
        ans[valid] = np.exp(-beta*y+logratio)
        return ans

    # Beyond this bound the first gamma density vanishes exactly.
    end = rootv
    norm = quad(lambda y: np.dot(weights,ratios(y)),0,end,
                epsabs=2e-10,epsrel=2e-10,limit=250)[0]
    tv = 0.5*quad(lambda y: np.dot(weights,np.abs(
        ratios(y)/norm-np.exp(-beta*y-y*y/2)/J)),0,end,
        epsabs=2e-8,epsrel=2e-7,limit=350)[0]
    tail = quad(lambda y: np.exp(-beta*y-y*y/2)/J,end,np.inf)[0]
    tv += tail/2
    mean_y = quad(lambda y: y*np.dot(weights,ratios(y))/norm,
                  0,end,epsabs=2e-9,limit=200)[0]
    mean_z = quad(lambda y: np.dot(weights*nodes,ratios(y))/norm,
                  0,end,epsabs=2e-9,limit=200)[0]
    return dict(n=n,beta=beta,normalizer_ratio=float(norm/J),
                joint_TV_quadrature=float(tv),mean_scaled_total_slack=mean_y,
                mean_quantile_slack=mean_z,
                quadrature_order=order)


def spectral_constants():
    w = mp.findroot(lambda z: mp.atan(1/z)-mp.atanh(z),(mp.mpf('.7'),mp.mpf('.8')))
    c = 4*mp.atanh(w)/(mp.pi*w)
    a = c*c*w*w
    U = (1/(2*w*w*(1+w*w))+mp.atanh(w)/(2*w**3))/c**3
    V = (1/(2*w*w*(1-w*w))-mp.atanh(w)/(2*w**3))/c**3
    v0 = 4*U*V/(U+V)
    kc = (1/((c*c-a)*V)-1/((c*c+a)*U))/2
    return w,c,v0,kc


def center(ell):
    w,c,_,_ = spectral_constants()

    def equations(cc,ww):
        L = mp.atan(1/ww)/ww
        U = mp.atanh(ww)/ww
        JL = -mp.im(mp.polylog(2,1j*ww))/ww+mp.pi*mp.log(ww)/(2*ww)
        JU = (mp.polylog(2,ww)-mp.polylog(2,-ww))/(2*ww)
        return ((ell+mp.log(cc))*L+JL-cc*mp.pi*ell/4,
                (ell+mp.log(cc))*U+JU-cc*mp.pi*ell/4)

    cc,ww = mp.findroot(equations,(c+mp.mpf('1.08')/ell,w),tol=mp.mpf('1e-44'))
    residual = max(abs(v) for v in equations(cc,ww))
    return cc,ww,residual


def make_figures(table):
    plt.rcParams.update({"font.family":"DejaVu Sans","font.size":10,
                         "axes.spines.top":False,"axes.spines.right":False,
                         "pdf.fonttype":42,"ps.fonttype":42})
    colors = { -2:"#3C70A4",0:"#00857C",2:"#C45B32" }
    fig,ax=plt.subplots(figsize=(6.8,3.65),layout="constrained")
    y=np.linspace(0,6,600)
    for beta in (-2,0,2):
        density=np.exp(-0.5*(y+beta)**2-0.5*np.log(2*np.pi)-log_ndtr(-beta))
        label=rf"$\beta={beta}$"+("  (half-normal)" if beta==0 else "")
        ax.plot(y,density,lw=2.2,color=colors[beta],label=label)
    ax.set(xlabel=r"Scaled unused mass $y=(M-S)/\sqrt{v}$",ylabel="Limiting density",
           xlim=(0,6),ylim=(0,None))
    ax.legend(frameon=False)
    ax.grid(alpha=.15)
    fig.savefig(FIGURES/"transition_profiles.pdf")
    fig.savefig(FIGURES/"transition_profiles.png",dpi=160)
    plt.close(fig)

    w,c,v0,kc=spectral_constants()
    ell=np.linspace(6,30,90)
    shift=np.array([float(center(mp.mpf(str(L)))[0]-c) for L in ell])
    # For theta=1, C=Q=1/(2*pi), theta*C*u*ell=ell*exp(ell).
    width=1/(float(kc)*np.sqrt(float(v0)*ell*np.exp(ell)))
    fig,ax=plt.subplots(figsize=(6.8,3.65),layout="constrained")
    ax.semilogy(ell,shift,lw=2.3,color="#00857C",label=r"Implicit displacement $c_\ell-c_*$")
    ax.semilogy(ell,width,lw=2.3,color="#C45B32",label=r"Window width for one unit of $\beta$")
    ax.set(xlabel=r"Logarithmic scale $\ell=\log(u/(2\pi))$",ylabel="Cutoff scale",
           xlim=(6,30))
    ax.grid(alpha=.17,which="both")
    ax.legend(frameon=False,loc="lower left")
    fig.savefig(FIGURES/"center_displacement.pdf")
    fig.savefig(FIGURES/"center_displacement.png",dpi=160)
    plt.close(fig)

    fig,ax=plt.subplots(figsize=(6.8,3.65),layout="constrained")
    for beta in (-2,0,2):
        rows=[r for r in table if r["beta"]==beta]
        ax.loglog([r["n"] for r in rows],[r["joint_TV_quadrature"] for r in rows],
                  "o-",lw=1.8,color=colors[beta],label=rf"$\beta={beta}$")
    ax.set(xlabel=r"Shape $n$ of each exact gamma band",ylabel="Joint TV distance (quadrature)")
    ax.grid(alpha=.17,which="both")
    ax.legend(frameon=False)
    fig.savefig(FIGURES/"finite_model_validation.pdf")
    fig.savefig(FIGURES/"finite_model_validation.png",dpi=160)
    plt.close(fig)


def main():
    table=[finite_model(n,beta) for beta in (-2,0,2) for n in (32,128,512,2048)]
    for beta in (-2,0,2):
        subset=[row for row in table if row["beta"]==beta]
        assert subset[-1]["joint_TV_quadrature"] < subset[0]["joint_TV_quadrature"]
        assert abs(subset[-1]["normalizer_ratio"]-1) < .05
    w,c,v0,kc=spectral_constants()
    centers=[]
    for ell in (10,20,40,100,1000):
        cc,ww,residual=center(mp.mpf(ell))
        centers.append(dict(ell=ell,c_ell=str(cc),w_ell=str(ww),
                            ell_times_shift=str(ell*(cc-c)),
                            equation_residual=str(residual)))
        assert residual < mp.mpf('1e-35')
    result={"status":"numerical diagnostics, not proof certificates",
            "model":"two independent Gamma(n,1) bands under the exact tilted law",
            "not_zeta_zeros":True,"finite_model":table,
            "implicit_centers":centers}
    (DATA/"numerical_validation.json").write_text(json.dumps(result,indent=2)+"\n")
    make_figures(table)
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
