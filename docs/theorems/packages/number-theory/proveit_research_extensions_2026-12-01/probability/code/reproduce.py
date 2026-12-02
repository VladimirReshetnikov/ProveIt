#!/usr/bin/env python3
"""Reproduce finite exact checks and scientific figures for joint stick energies.

Run from any directory: python3 path/to/code/reproduce.py

Exact checks use only fractions.Fraction. NumPy, SciPy, and Matplotlib are
used solely for scalar roots, numerical diagnostics, and figures. None of
the finite checks proves the infinite-environment theorem.
"""
from __future__ import annotations

import csv
from fractions import Fraction as F
import itertools
import json
import math
from pathlib import Path
import platform
import random

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import scipy
from scipy.integrate import quad
from scipy.optimize import brentq


ROOT = Path(__file__).resolve().parent.parent
CHECKS = ROOT / "checks"
FIGURES = ROOT / "figures"


def fs(x: F) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def save_json(name: str, value: object) -> None:
    (CHECKS / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def step_density(digits, weights, contractions):
    """Enumerate exact prefix cylinders, with a uniform residual suffix."""
    branches = {F(0): F(1)}
    residual = F(1)
    for u in contractions:
        piece = residual * (1-u)
        nxt = {}
        for location, probability in branches.items():
            for b, w in zip(digits, weights):
                x = location + piece*b
                nxt[x] = nxt.get(x, F(0)) + probability*w
        branches = nxt
        residual *= u
    events = {}
    for x, p in branches.items():
        events[x] = events.get(x, F(0)) + p/residual
        events[x+residual] = events.get(x+residual, F(0)) - p/residual
    events.setdefault(F(0), F(0))
    events.setdefault(F(1), F(0))
    points = sorted(events)
    density = F(0)
    segments = []
    for x, y in zip(points, points[1:]):
        density += events[x]
        assert density >= 0
        if density and y > x:
            segments.append((x,y,density))
    density += events[points[-1]]
    assert density == 0
    assert all(0 <= x < y <= 1 for x,y,_ in segments)
    return segments, residual, len(branches)


def raw_moment(segments, degree: int) -> F:
    return sum((v*(b**(degree+1)-a**(degree+1))/F(degree+1)
                for a,b,v in segments), F(0))


def energy(segments) -> F:
    return sum(((b-a)*v*v for a,b,v in segments), F(0))


def autocorrelation(segments, shift: F) -> F:
    """Integral f(x)f(x+shift) dx, using two sorted interval lists."""
    i = j = 0
    total = F(0)
    while i < len(segments) and j < len(segments):
        a,b,v = segments[i]
        c,d,w = segments[j]
        c -= shift
        d -= shift
        left, right = max(a,c), min(b,d)
        if right > left:
            total += (right-left)*v*w
        if b <= d:
            i += 1
        if d <= b:
            j += 1
    return total


def wasserstein1(left, right) -> F:
    """Exact integral of the absolute CDF difference of step densities."""
    events = {F(0):F(0), F(1):F(0)}
    for sign, seg in [(1,left),(-1,right)]:
        for a,b,v in seg:
            events[a] = events.get(a,F(0)) + sign*v
            events[b] = events.get(b,F(0)) - sign*v
    points = sorted(events)
    derivative = difference = area = F(0)
    for a,b in zip(points,points[1:]):
        derivative += events[a]
        end = difference + derivative*(b-a)
        if difference*end >= 0:
            area += (b-a)*(abs(difference)+abs(end))/2
        else:
            area += (b-a)*(difference*difference+end*end)/(2*(abs(difference)+abs(end)))
        difference = end
    assert difference == 0
    assert derivative+events[points[-1]] == 0
    return area


def beta(digits, weights) -> F:
    return sum((weights[i]*weights[j]/(digits[j]-digits[i])
                for i in range(len(digits)) for j in range(i+1,len(digits))),F(0))


LAWS = [
    ("equispaced_four", [F(0),F(1,3),F(2,3),F(1)], [F(1,4)]*4),
    ("unequally_spaced_four", [F(0),F(1,5),F(4,5),F(1)], [F(1,4)]*4),
]


def exact_density_checks():
    cases = [
        [F(2,3)],
        [F(1,2),F(2,3)],
        [F(2,3),F(3,5),F(4,7)],
        [F(1,2),F(2,3),F(3,5),F(4,7)],
        [F(1,7),F(2,3),F(3,5)],
        [F(7,8),F(2,3),F(3,5)],
    ]
    records = []
    weak_records = []
    for name,digits,weights in LAWS:
        mean = sum((w*b for b,w in zip(digits,weights)),F(0))
        variance = sum((w*(b-mean)**2 for b,w in zip(digits,weights)),F(0))
        a = sum((w*w for w in weights),F(0))
        for us in cases:
            seg,residual,branches = step_density(digits,weights,us)
            suffix,_,_ = step_density(digits,weights,us[1:])
            z = energy(seg)
            zp = energy(suffix)
            u = us[0]
            diagonal = a*zp/u
            remainder = sum((weights[i]*weights[j]*
                             autocorrelation(suffix,(1-u)*(digits[i]-digits[j])/u)/u
                             for i in range(len(digits)) for j in range(len(digits))
                             if i != j),F(0))
            assert z == diagonal+remainder
            assert raw_moment(seg,0) == 1
            assert 1 <= z <= 1/residual
            assert autocorrelation(seg,F(0)) == z
            for shift in [F(0),F(1,7),F(2,3),F(1)]:
                assert autocorrelation(seg,shift) == autocorrelation(seg,-shift)
                assert 0 <= autocorrelation(seg,shift) <= z
            prefix_residual = F(1)
            pieces = []
            for head in us:
                pieces.append(prefix_residual*(1-head))
                prefix_residual *= head
            expected_mean = mean*sum(pieces,F(0))+residual/2
            expected_variance = variance*sum((b*b for b in pieces),F(0))+residual*residual/12
            assert raw_moment(seg,1) == expected_mean
            assert raw_moment(seg,2) == expected_mean**2+expected_variance
            if u == F(1,7):
                assert remainder == 0
            if u == F(7,8):
                assert remainder > 0
            records.append({
                "law":name, "contractions":[fs(x) for x in us],
                "prefix_length":len(us), "distinct_prefix_locations":branches,
                "positive_density_segments":len(seg), "residual":fs(residual),
                "energy":fs(z), "suffix_energy":fs(zp),
                "diagonal_contribution":fs(diagonal), "overlap_remainder":fs(remainder),
                "normalization":fs(raw_moment(seg,0)), "mean":fs(expected_mean),
                "variance":fs(expected_variance), "recursion_exact":True,
            })
        us = cases[3]
        prev,residual,_ = step_density(digits,weights,[])
        for n in range(1,len(us)+1):
            curr,next_residual,_ = step_density(digits,weights,us[:n])
            dist = wasserstein1(prev,curr)
            assert 0 <= dist <= residual
            weak_records.append({"law":name,"from_stage":n-1,"to_stage":n,
                                 "exact_W1_distance":fs(dist),
                                 "coupling_upper_bound":fs(residual),
                                 "bound_holds":True})
            prev,residual = curr,next_residual
    result = {"arithmetic":"exact fractions.Fraction",
              "scope":"Finite instances of recursion, energy, moments and approximation bounds; not a proof of an infinite limit.",
              "density_cases":records,"W1_approximation_cases":weak_records,
              "case_count":len(records),"W1_case_count":len(weak_records),
              "all_passed":True}
    save_json("exact_density_checks.json",result)
    return result


def subsets(m):
    for mask in range(1,1<<m):
        yield tuple(i for i in range(m) if mask & (1<<i))


def exact_boundary_checks():
    q = [F(1,4),F(1,4),F(1,3)]
    log2_cardinality = [2,2,6]
    records = []
    for js in subsets(3):
        total = sum((q[i] for i in js),F(0))
        power = sum((log2_cardinality[i]*q[i] for i in js),F(0))
        lhs = 1-total
        if power.denominator == 1:
            coefficient = F(1,2**power.numerator)
            certificate = lhs-coefficient
            kind = "rational difference"
            expression = fs(coefficient)
        else:
            assert power.denominator == 2
            coefficient = F(1,2**(power.numerator//2+1))
            assert lhs > 0 and coefficient > 0
            certificate = lhs*lhs-2*coefficient*coefficient
            kind = "squared positive-side comparison: (1-Q)^2 - 2c^2"
            expression = fs(coefficient)+" * sqrt(2)"
        assert certificate >= 0
        status = "boundary equality" if certificate == 0 else "strict finite-side inequality"
        assert (certificate == 0) == (js == (0,1))
        records.append({"subset":[i+1 for i in js],"Q":fs(total),
                        "1_minus_Q":fs(lhs),"H_divided_by_log_2":fs(power),
                        "exp_minus_H":expression,"certificate_type":kind,
                        "exact_certificate":fs(certificate),"status":status})
    result = {"arithmetic":"exact rational arithmetic and positive-side squaring",
              "q":[fs(x) for x in q],"cardinalities":[4,4,64],
              "all_seven_subsets":records,"governing_subset":[1,2],
              "weighted_product_theta":["3/10","3/10","2/5"],
              "exact_tail_exponent":"5/6","exact_lower_tail_constant":"1/2",
              "all_passed":True}
    save_json("exact_boundary_checks.json",result)
    return result


def kappa(h: float) -> float:
    assert h > 1
    # Divide the defining equation by k to avoid selecting its zero root.
    def equation(k):
        return h-1 if k == 0 else -math.expm1(-h*k)/k-1
    return brentq(equation,0.0,1.0,xtol=1e-14,rtol=1e-14)


def subset_gap(h,q,js):
    Q = sum(q[i] for i in js)
    H = sum(h[i]*q[i] for i in js)
    return -math.expm1(-H)-Q


def numerical_prefix_checks():
    rng = random.Random(20261201)
    total_tests = 0
    accepted = rejected = excluded_near_boundary = 0
    for _ in range(1800):
        m = rng.randint(1,8)
        h = [rng.uniform(1.005,6.0) for _ in range(m)]
        raw = [rng.expovariate(1) for _ in range(m)]
        scale = rng.uniform(.01,1.2)/sum(raw)
        q = [scale*x for x in raw]
        order = sorted(range(m),key=h.__getitem__)
        gaps = [subset_gap(h,q,js) for js in subsets(m)]
        prefix = [subset_gap(h,q,order[:k]) for k in range(1,m+1)]
        total_tests += len(gaps)
        if min(abs(x) for x in gaps) < 1e-11:
            excluded_near_boundary += 1
            continue
        all_ok = min(gaps) > 0
        prefix_ok = min(prefix) > 0
        assert all_ok == prefix_ok
        accepted += int(all_ok)
        rejected += int(not all_ok)
    result = {"kind":"Floating-point diagnostic, not an exact certificate or a proof",
              "seed":20261201,"sample_count":1800,"dimension_range":[1,8],
              "subset_inequalities_evaluated":total_tests,"matching_finite_classifications":accepted,
              "matching_infinite_classifications":rejected,
              "excluded_near_boundary":excluded_near_boundary,"discrepancies":0}
    save_json("prefix_diagnostics.json",result)
    return result


def numerical_overlap_checks():
    records = []
    for name,digits,weights in LAWS:
        seg,_,_ = step_density(digits,weights,[F(2,3),F(3,5)])
        # Every breakpoint of the step-density autocorrelation is an endpoint difference.
        endpoints = {x for a,b,_ in seg for x in (a,b)}
        knots = sorted({F(0),F(1)} | {x-y for x in endpoints for y in endpoints if 0 < x-y < 1})
        kvals = [autocorrelation(seg,v) for v in knots]
        floating_knots = np.array([float(x) for x in knots])
        floating_values = np.array([float(x) for x in kvals])
        def kfun(v):
            return float(np.interp(v,floating_knots,floating_values))
        integral = 0.0
        error = 0.0
        for i in range(len(digits)):
            for j in range(i+1,len(digits)):
                d = float(digits[j]-digits[i])
                val,err = quad(lambda v:kfun(v)/(d+v),0,1,
                               points=floating_knots[1:-1],
                               epsabs=2e-12,epsrel=2e-12,limit=1000)
                factor = 2*float(weights[i]*weights[j])
                integral += factor*val
                error += factor*err
        bound = beta(digits,weights)
        assert integral <= float(bound)+1e-10
        assert integral > 0
        # Autocorrelation mass also has an exact integral because it is piecewise linear.
        exact_k_mass = sum(((b-a)*(x+y)/2 for a,b,x,y in
                            zip(knots,knots[1:],kvals,kvals[1:])),F(0))
        assert exact_k_mass == F(1,2)
        records.append({"law":name,"suffix_contractions":["2/3","3/5"],
                        "conditional_remainder_mean_numerical":integral,
                        "quadrature_error_estimate_not_certified":error,
                        "exact_conditional_upper_bound_beta":fs(bound),
                        "autocorrelation_integral_exact":fs(exact_k_mass),
                        "autocorrelation_breakpoint_count":len(knots),
                        "bound_diagnostic_passed":True})
    result = {"kind":"Numerical overlap integrals, with exact rational autocorrelation geometry",
              "scope":"Quadrature error estimates are not interval-certified; the general bound is proved in the manuscript.",
              "records":records}
    save_json("overlap_diagnostics.json",result)
    return result


def tables_and_figures():
    h = [math.log(4),math.log(4),math.log(64)]
    theta = [.3,.3,.4]
    rows = []
    for js in subsets(3):
        weight = sum(theta[i] for i in js)
        entropy = sum(theta[i]*h[i] for i in js)/weight
        root = kappa(entropy)
        rows.append({"subset":"{"+",".join(str(i+1) for i in js)+"}",
                     "total_weight":weight,"weighted_entropy":entropy,
                     "kappa":root,"product_threshold":root/weight,
                     "is_entropy_prefix":js in [(0,),(0,1),(0,1,2)]})
    with (CHECKS/"subset_thresholds.csv").open("w",newline="") as stream:
        writer = csv.DictWriter(stream,fieldnames=list(rows[0]))
        writer.writeheader(); writer.writerows(rows)
    plt.rcParams.update({"font.family":"DejaVu Sans","font.size":11,
                         "axes.titlesize":14,"axes.labelsize":12,
                         "legend.fontsize":10,"xtick.labelsize":10,"ytick.labelsize":10,
                         "pdf.fonttype":42,"ps.fonttype":42,
                         "axes.spines.top":False,"axes.spines.right":False,
                         "savefig.facecolor":"white"})
    blue = "#185a8d"
    pale_blue = "#d4e8f2"
    orange = "#b86028"
    pale_orange = "#f8dfc9"
    purple = "#6a365f"
    xx,yy = np.meshgrid(np.linspace(0,1,701),np.linspace(0,1,701))
    gg = -np.expm1(-math.log(4)*xx-math.log(64)*yy)-xx-yy
    status = np.zeros_like(gg)
    status[gg>0] = 1
    status[(gg>0)&(xx<.5)] = 2
    fig,ax = plt.subplots(figsize=(7.3,5.7),layout="constrained")
    ax.contourf(xx,yy,status,levels=[-.5,.5,1.5,2.5],
                colors=["#f6f6f6",pale_orange,pale_blue])
    ax.contour(xx,yy,gg,levels=[0],colors=[orange],linewidths=1.7)
    ycorner = brentq(lambda y:-math.expm1(-math.log(4)*.5-math.log(64)*y)-.5-y,
                     1e-9,.5-1e-12,xtol=1e-14)
    ax.plot([.5,.5],[0,ycorner],color=blue,lw=2.2,ls=(0,(5,3)))
    ax.scatter([.5],[1/3],s=76,marker="o",facecolor="white",edgecolor=purple,lw=2,zorder=5)
    ax.annotate("Exact example\n$(1/2,1/3)$: infinite",xy=(.5,1/3),xytext=(.67,.48),
                arrowprops={"arrowstyle":"->","color":purple,"lw":1.2},
                fontsize=10,color=purple,ha="center")
    ax.text(.19,.40,"Finite joint moment",ha="center",color=blue,fontsize=12)
    ax.text(.67,.15,"Full-set test passes;\nproper subset fails",ha="center",color=orange,fontsize=10)
    ax.text(.76,.78,"Infinite",ha="center",color="#707070",fontsize=11)
    ax.set(xlim=(0,1),ylim=(0,1),xlabel=r"Combined exponent $x=q_1+q_2$",
           ylabel=r"Third exponent $y=q_3$",
           title="Exact moment region for digit counts 4, 4, 64")
    ax.grid(alpha=.18,lw=.6)
    fig.text(.5,-.015,"Blue: both prefix inequalities are strict. Dashed and curved critical boundaries are excluded.",
             ha="center",fontsize=9,color="#555555")
    for ext in ["pdf","png"]:
        fig.savefig(FIGURES/f"moment_domain.{ext}",dpi=200,bbox_inches="tight")
    plt.close(fig)

    ts = np.linspace(.001,.999,700)
    pair = .5/ts
    full = np.array([kappa((3-2*t)*math.log(4)) for t in ts])
    frontier = np.minimum(pair,full)
    tc = brentq(lambda t:.5/t-kappa((3-2*t)*math.log(4)),.51,.8,xtol=1e-14)
    sc = .5/tc
    fig,ax = plt.subplots(figsize=(7.3,5.3),layout="constrained")
    ax.axvspan(0,tc,color=pale_blue,alpha=.6)
    ax.axvspan(tc,1,color=pale_orange,alpha=.6)
    ax.plot(ts,full,color=blue,lw=1.7,ls="--",label="Full collection threshold")
    ax.plot(ts,pair,color=orange,lw=1.7,ls="-.",label="First two laws threshold")
    ax.plot(ts,frontier,color=purple,lw=2.8,label="Exact product tail exponent")
    ax.axvline(tc,color="#666666",lw=1,ls=":")
    ax.scatter([.6],[5/6],color=purple,s=45,zorder=5)
    ax.annotate(r"$t=3/5$: $s_*=5/6$",xy=(.6,5/6),xytext=(.70,1.08),
                arrowprops={"arrowstyle":"->","color":purple,"lw":1.1},color=purple,fontsize=10)
    ax.text(.23,.52,"Full collection controls",ha="center",color=blue,fontsize=10)
    ax.text(.78,.52,"Proper subset controls",ha="center",color=orange,fontsize=10)
    ax.set(xlim=(0,1),ylim=(.47,1.20),xlabel=r"Weight $t$ in $\theta=(t/2,t/2,1-t)$",
           ylabel=r"Critical product moment $s_*(\theta)$",
           title="Heavy-tail phases for digit counts 4, 4, 64")
    ax.grid(alpha=.18,lw=.6)
    ax.legend(loc="upper left",frameon=False)
    fig.text(.5,-.015,f"Transition: t = {tc:.9f}, s = {sc:.9f}. Scalar roots are numerical.",
             ha="center",fontsize=9,color="#555555")
    for ext in ["pdf","png"]:
        fig.savefig(FIGURES/f"product_tail_phases.{ext}",dpi=200,bbox_inches="tight")
    plt.close(fig)
    with (CHECKS/"phase_curve.csv").open("w",newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["t","full_collection_threshold","first_pair_threshold","exact_threshold"])
        writer.writerows(zip(ts,full,pair,frontier))
    result = {"kind":"Scalar root computations and scientific plots; numerical, not interval-certified",
              "kappa_log4":kappa(math.log(4)),"kappa_log64":kappa(math.log(64)),
              "moment_region_corner_y":ycorner,"phase_transition_t":tc,"phase_transition_s":sc,
              "subset_thresholds":rows,
              "defining_root_residual_at_transition":abs(-math.expm1(-(3-2*tc)*math.log(4)*sc)-sc),
              "figure_paths":["figures/moment_domain.pdf","figures/moment_domain.png",
                              "figures/product_tail_phases.pdf","figures/product_tail_phases.png"]}
    save_json("numerical_constants.json",result)
    return result


def main():
    CHECKS.mkdir(parents=True,exist_ok=True)
    FIGURES.mkdir(parents=True,exist_ok=True)
    density = exact_density_checks()
    boundary = exact_boundary_checks()
    overlap = numerical_overlap_checks()
    prefix = numerical_prefix_checks()
    constants = tables_and_figures()
    summary = {
        "exact_arithmetic":{
            "density_recursion_cases":density["case_count"],
            "W1_approximation_cases":density["W1_case_count"],
            "boundary_subsets":len(boundary["all_seven_subsets"]),
            "autocorrelation_mass_checks":len(overlap["records"]),
            "all_passed":True},
        "numerical_diagnostics":{
            "prefix_samples":prefix["sample_count"],
            "prefix_discrepancies":prefix["discrepancies"],
            "conditional_overlap_examples":len(overlap["records"]),
            "root_residual":constants["defining_root_residual_at_transition"]},
        "versions":{"python":platform.python_version(),"numpy":np.__version__,
                    "scipy":scipy.__version__,"matplotlib":matplotlib.__version__},
        "scope":"These checks support finite algebra and illustrations. The manuscript proves the infinite and asymptotic statements. No Lean proof or certified numerical enclosure is claimed."
    }
    save_json("verification_summary.json",summary)
    print(json.dumps(summary,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
