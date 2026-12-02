#!/usr/bin/env python3
"""Reproducible checks for critical_faces.tex; not a formal proof.

The exact extraction formula is evaluated in two independent finite ways.
Large-n checks use log-space multinomial summation. Periodic constants use
exact Fraction arithmetic in Q[u]/(u^3-1), plus a positive-series check.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import gammaln

ROOT = Path(__file__).resolve().parents[1]
WEIGHTS = (1, 4, 16)


def exact_formula(n: int, q: int) -> int:
    return sum(
        math.comb(n, k1) * math.comb(n-k1, k2)
        * 4**k2 * 16**(n-k1-k2) * q**min(k1, k2, n-k1-k2)
        for k1 in range(n+1) for k2 in range(n-k1+1)
    )


def exact_word_dynamic(n: int, q: int) -> int:
    counts = {(0, 0, 0): 1}
    for _ in range(n):
        nxt = {}
        for state, count in counts.items():
            for j, weight in enumerate(WEIGHTS):
                target = list(state)
                target[j] += 1
                target = tuple(target)
                nxt[target] = nxt.get(target, 0) + weight*count
        counts = nxt
    return sum(count*q**min(state) for state, count in counts.items())


def water(q: float) -> tuple[float, float, np.ndarray, np.ndarray]:
    if q <= 4:
        y = q
    elif q <= 64:
        y = 2*math.sqrt(q)
    else:
        y = 4*q**(1/3)
    B = sum(max(w, y) for w in WEIGHTS)
    p = np.array([max(w, y)/B for w in WEIGHTS])
    v = np.array([max(0, math.log(y/w))/math.log(q) for w in WEIGHTS])
    return y, B, p, v


def normalized_numeric(n: int, q: int) -> float:
    """Return Q_n/B^n using only nonnegative log-space row sums."""
    B = water(q)[1]
    logfac = gammaln(np.arange(n+1)+1)
    answer = 0.0
    offset = logfac[n]-n*math.log(B)
    for k1 in range(n+1):
        k2 = np.arange(n-k1+1)
        k3 = n-k1-k2
        logs = (offset-logfac[k1]-logfac[k2]-logfac[k3]
                +k2*math.log(4)+k3*math.log(16)
                +np.minimum(np.minimum(k1, k2), k3)*math.log(q))
        answer += float(np.exp(logs).sum())
    return answer


def solve_fractions(matrix: list[list[F]], target: list[F]) -> list[F]:
    a = [row[:] + [val] for row, val in zip(matrix, target)]
    n = len(target)
    for col in range(n):
        pivot = next(i for i in range(col, n) if a[i][col])
        a[col], a[pivot] = a[pivot], a[col]
        norm = a[col][col]
        a[col] = [v/norm for v in a[col]]
        for i in range(n):
            if i != col:
                factor = a[i][col]
                a[i] = [x-factor*y for x, y in zip(a[i], a[col])]
    return [a[i][-1] for i in range(n)]


def periodic_exact(q: int) -> list[F]:
    cube = round(q**(1/3))
    assert cube**3 == q and q > 64
    mu = (F(4*cube), F(cube), F(cube, 4))
    inv = [1/x for x in mu]
    denominator = [1-F(1,q), -sum(inv),
                   sum(inv[i]*inv[j] for i in range(3) for j in range(i+1,3))]
    matrix = [[denominator[(i-j)%3] for j in range(3)] for i in range(3)]
    return solve_fractions(matrix, [1-F(1,q), F(0), F(0)])


def truncated_lattice(q: int, cutoff: int = 40) -> tuple[list[float], float]:
    cube = q**(1/3)
    mu = (4*cube, cube, cube/4)
    sums = [0.0, 0.0, 0.0]
    # Unique classification: first zero coordinate, to avoid overlap.
    for zero in range(3):
        ranges = [range(1, cutoff+1) if j < zero else range(cutoff+1)
                  for j in range(3)]
        ranges[zero] = range(1)
        for z0 in ranges[0]:
            for z1 in ranges[1]:
                for z2 in ranges[2]:
                    z = (z0,z1,z2)
                    sums[sum(z)%3] += math.prod(mu[j]**(-z[j]) for j in range(3))
    tail = sum(x**(-cutoff-1) for x in mu)/math.prod(1-1/x for x in mu)
    return sums, tail


def exponent_and_constant(q: int, residue: int = 0) -> tuple[float, float]:
    if q < 4:
        return 0.0, 1.0
    if q == 4:
        return 0.0, 0.5
    if q < 64:
        s = 2*math.sqrt(q)/water(q)[1]
        const = (1+1/(2*math.sqrt(q)-1)+1/(math.sqrt(q)/2-1))/math.sqrt(4*math.pi*s)
        return 0.5, const
    if q == 64:
        return 0.5, 7*math.sqrt(3)/(20*math.sqrt(math.pi))
    coeff = periodic_exact(q)[residue]
    return 1.0, float(coeff)*3*math.sqrt(3)/(2*math.pi)


def make_figure(rows: list[dict]) -> None:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    plt.rcParams.update({"font.size":10,"axes.spines.top":False,
                         "axes.spines.right":False,"savefig.bbox":"tight"})
    fig, axes = plt.subplots(1,2,figsize=(10.8,4.1),constrained_layout=True)
    colors = {2:"#30638e",4:"#48a9a6",16:"#d49b31",64:"#bd5d36",512:"#794c8d"}
    for q in [2,4,16,64,512]:
        selected = [r for r in rows if r["q"]==q and (q!=512 or r["n"]%3==0)]
        axes[0].loglog([r["n"] for r in selected],
                       [r["normalized"] for r in selected],"o-",ms=3,
                       color=colors[q],label=f"q = {q}")
        axes[1].semilogx([r["n"] for r in selected],
                         [r["ratio_to_asymptotic"] for r in selected],"o-",ms=3,
                         color=colors[q],label=f"q = {q}")
    axes[0].set(xlabel="Copies n",ylabel=r"Extractable dimension $Q_n/B^n$",
                title="Different polynomial losses")
    axes[1].axhline(1,color="#888888",lw=1,ls="--")
    axes[1].set(xlabel="Copies n",ylabel="Exact sum / proved leading asymptotic",
                title="Convergence to the proved constants")
    axes[0].legend(frameon=False,loc="lower left")
    for ax in axes:
        ax.grid(True,alpha=.15)
    out=ROOT/"figures"
    out.mkdir(exist_ok=True)
    fig.savefig(out/"finite_copy_phases.pdf")
    fig.savefig(out/"finite_copy_phases.png",dpi=180)
    plt.close(fig)


def main() -> None:
    parser=argparse.ArgumentParser()
    parser.add_argument("--quick",action="store_true")
    args=parser.parse_args()
    exact_checks=0
    exact_examples={}
    for n in range(0,19):
        for q in [2,4,16,64,512]:
            x=exact_formula(n,q)
            assert x==exact_word_dynamic(n,q)
            exact_checks+=1
            if n in [1,2,3,6]:
                exact_examples[f"n={n},q={q}"]=str(x)
            assert math.isclose(normalized_numeric(n,q),x/water(q)[1]**n,
                                rel_tol=5e-12,abs_tol=1e-14)
    stationary=[]
    for q in [2,3,4,5,16,63,64,65,512]:
        y,B,p,v=water(q)
        assert abs(p.sum()-1)<1e-12 and abs(v.sum()-1)<1e-12
        assert np.allclose(p,np.array(WEIGHTS)*q**v/B,rtol=1e-12,atol=1e-12)
        active=np.flatnonzero(np.abs(p-p.min())<1e-12)
        positive=np.flatnonzero(v>1e-12)
        assert set(positive)<=set(active)
        stationary.append({"q":q,"y":y,"B":B,"p":p.tolist(),"v":v.tolist(),
                           "active_cut_count":len(active),"minimal_face_dimension":len(positive)-1})
    coeffs=periodic_exact(512)
    trunc,tail=truncated_lattice(512)
    for exact,approx in zip(coeffs,trunc):
        assert abs(float(exact)-approx)<=tail+2e-13
    rows=[]
    ns=[24,72,216,648] if args.quick else [24,72,216,648,1296,2592]
    for q in [2,4,16,64,512]:
        grid=ns if q!=512 else [n+r for n in ns for r in range(3)]
        for n in grid:
            value=normalized_numeric(n,q)
            beta,const=exponent_and_constant(q,n%3)
            rows.append({"q":q,"n":n,"B":water(q)[1],"beta":beta,
                         "constant":const,"normalized":value,
                         "ratio_to_asymptotic":value*n**beta/const})
    # These checks are convergence diagnostics, deliberately not proof claims.
    for q in [2,4,16,64,512]:
        end=[r for r in rows if r["q"]==q and r["n"]>=max(ns)]
        assert all(abs(r["ratio_to_asymptotic"]-1)<.16 for r in end)
    result={
        "exact_integer_checks":exact_checks,"exact_examples":exact_examples,
        "stationary_checks":stationary,
        "q512_lattice_coefficients":[str(x) for x in coeffs],
        "q512_leading_constants":[float(x)*3*math.sqrt(3)/(2*math.pi) for x in coeffs],
        "positive_series_cutoff":40,"positive_series_tail_bound":tail,
        "positive_series_values":trunc,"asymptotic_comparisons":rows,
        "status":"All checks passed. Numerical diagnostics do not replace the proof."
    }
    out=ROOT/"checks"
    out.mkdir(exist_ok=True)
    (out/"verification.json").write_text(json.dumps(result,indent=2)+"\n")
    lines=[result["status"],f"Exact finite checks: {exact_checks}",
           "q=512 periodic lattice coefficients: "+", ".join(map(str,coeffs)),
           "q=512 leading constants: "+", ".join(f"{x:.12g}" for x in result["q512_leading_constants"]),
           f"Positive series tail bound at cutoff 40: {tail:.3e}",
           "", " q      n       beta      Q_n / (C B^n n^-beta)"]
    lines += [f"{r['q']:3d}  {r['n']:5d}       {r['beta']:3.1f}       {r['ratio_to_asymptotic']:.10f}" for r in rows]
    (out/"verification.txt").write_text("\n".join(lines)+"\n")
    make_figure(rows)
    print("\n".join(lines[:6]))


if __name__=="__main__":
    main()
