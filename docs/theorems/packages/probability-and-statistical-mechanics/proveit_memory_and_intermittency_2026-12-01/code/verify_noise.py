#!/usr/bin/env python3
"""Finite exact checks for the hypergraph refresh identities.

This checks finite algebraic identities used in the proof, not the
asymptotic theorem.  All Fourier coefficients and generator calculations
use integer Walsh transforms; no random simulation is used.
"""
from itertools import combinations
from math import comb
from pathlib import Path
import json
import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def walsh(a):
    a = np.asarray(a, dtype=np.int64).copy()
    h = 1
    while h < len(a):
        for i in range(0, len(a), 2*h):
            x = a[i:i+h].copy()
            y = a[i+h:i+2*h].copy()
            a[i:i+h], a[i+h:i+2*h] = x+y, x-y
        h *= 2
    return a


def data(n, r):
    edges = list(combinations(range(n), r))
    E = len(edges)
    subsets = {j: list(combinations(range(n), j)) for j in range(1, r+1)}
    update_masks = {}
    for j, subs in subsets.items():
        update_masks[j] = [sum(1 << i for i,e in enumerate(edges)
                               if set(a) <= set(e)) for a in subs]
    sizes = np.array([s.bit_count() for s in range(1 << E)], dtype=np.int64)
    shadows = {j: np.array([sum(bool(s & mask) for mask in masks)
                           for s in range(1 << E)], dtype=np.int64)
               for j,masks in update_masks.items()}
    for j in range(1, r):
        assert np.all(shadows[j]*comb(r,j+1) <= shadows[j+1]*comb(r,j))
    # Per-edge refresh rate: each edge belongs to exactly C(r,j) update sets.
    for j,masks in update_masks.items():
        for e in range(E):
            assert sum(bool(mask & (1 << e)) for mask in masks) == comb(r,j)
    return edges, update_masks, sizes, shadows


def functions(edges, n, r):
    E = len(edges)
    count = np.array([x.bit_count() for x in range(1 << E)], dtype=np.int64)
    clique_masks = [sum(1 << i for i,e in enumerate(edges) if set(e) <= set(v))
                    for v in combinations(range(n), r+1)]
    clique_count = np.array([sum((x & m) == m for m in clique_masks)
                             for x in range(1 << E)], dtype=np.int64)
    return {
        "contains_complete_r_plus_one": (clique_count > 0).astype(np.int64),
        "parity_of_complete_r_plus_one_count": clique_count % 2,
        "at_least_half_the_edges": (count >= (E+1)//2).astype(np.int64),
        "parity_of_edge_count": count % 2,
    }


def check_function(f, masks, sizes, shadows, r):
    N = len(f)
    E = N.bit_length()-1
    w = walsh(f)
    mass = w*w
    total_mass = int(sum(mass[1:]))
    # Var = q(1-q), with both sides multiplied by N^2.
    assert total_mass == int(f.sum())*(N-int(f.sum()))
    flips = sum(int(np.abs(f - f[np.arange(N) ^ (1 << e)]).sum())
                for e in range(E))
    assert 4*int(np.dot(sizes, mass)) == N*flips
    # Independently build the block heat-bath generator in configuration space.
    for j, update_masks in masks.items():
        max_b = max(m.bit_count() for m in update_masks)
        denominator = 1 << max_b
        # We first omit the normalization 1/C(r,j), which is applied on
        # both sides of the eigenvalue identity.
        generator_numerator = np.zeros(N, dtype=np.int64)
        for m in update_masks:
            outside = np.arange(N) & ~m
            group_sum = np.bincount(outside, weights=f, minlength=N).astype(np.int64)
            factor = denominator // (1 << m.bit_count())
            generator_numerator += factor*group_sum[outside] - denominator*f
        transformed = walsh(generator_numerator)
        assert np.array_equal(transformed, -denominator*shadows[j]*w)
    normalized = mass[1:] / total_mass
    times = np.array([0., .01, .05, .1, .3, 1., 3., 10.])
    correlations = {}
    for j in range(1, r+1):
        lambdas = shadows[j][1:] / comb(r,j)
        correlations[j] = [float(normalized @ np.exp(-t*lambdas)) for t in times]
    for j in range(1,r):
        assert np.all(np.array(correlations[j]) + 1e-14 >= correlations[j+1])
    return {
        "mean": float(f.mean()), "variance": total_mass/N**2,
        "total_influence": flips/N, "spectral_mean_edges": float(normalized @ sizes[1:]),
        "times": times.tolist(), "normalized_correlations": correlations,
        "integer_generator_identity": "PASS", "parseval_influence_identity": "PASS",
        "clock_ordering": "PASS"
    }, normalized


def main():
    results = {"method": "Exhaustive configurations; integer Walsh and generator identities.",
               "scope": "Finite identities only; not numerical evidence for an asymptotic proof.",
               "cases": {}}
    plotting = []
    for n,r in [(5,2), (5,3)]:
        edges,masks,sizes,shadows = data(n,r)
        case = {"vertices": n, "uniformity": r, "edges": len(edges),
                "configurations": 1 << len(edges), "functions": {}}
        for name,f in functions(edges,n,r).items():
            record, spectral = check_function(f,masks,sizes,shadows,r)
            case["functions"][name] = record
            if name == "contains_complete_r_plus_one":
                plotting.append((n,r,spectral,shadows))
        results["cases"][f"n{n}_r{r}"] = case
    (ROOT/"results").mkdir(exist_ok=True)
    (ROOT/"results/noise_checks.json").write_text(json.dumps(results,indent=2)+"\n")
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.family":"DejaVu Sans", "font.size":10,
                         "axes.spines.top":False,"axes.spines.right":False})
    fig,axes = plt.subplots(1,2,figsize=(10.4,3.7),constrained_layout=True)
    colors = ["#136f63", "#d18a24", "#713e83"]
    t = np.linspace(0,1.5,301)
    for ax,(n,r,spectral,shadows) in zip(axes,plotting):
        for j in range(1,r+1):
            lambdas=shadows[j][1:]/comb(r,j)
            curve=np.exp(-np.outer(t,lambdas)) @ spectral
            ax.plot(t,curve,label=f"{j}-vertex update",color=colors[j-1],lw=2)
        ax.set_title(f"{r}-uniform hypergraphs on {n} vertices")
        ax.set_xlabel("Time (each edge refreshes at rate 1)")
        ax.set_ylabel("Normalized correlation")
        ax.set_ylim(-.02,1.02)
        ax.legend(frameon=False)
        ax.grid(alpha=.15)
    fig.suptitle("Exact finite examples: contains a complete (r + 1)-vertex hypergraph",fontsize=12)
    (ROOT/"figures").mkdir(exist_ok=True)
    fig.savefig(ROOT/"figures/finite_noise_comparison.pdf")
    fig.savefig(ROOT/"figures/finite_noise_comparison.png",dpi=170)
    print("PASS: 8 invariant Boolean functions, 2,048 enumerated configurations across two spaces.")
    print("Exact integer checks: Parseval, pivotal influence, all block generators, normalized clock rates.")
    print("All shadow orderings and covariance orderings passed.")


if __name__ == "__main__":
    main()
