#!/usr/bin/env python3
"""Reproduce the exact exponent calculations and scientific figure.

All asserted identities and inequalities use fractions.Fraction.  Floating
point is used only for CSV decimal columns and plotting.  The grid checks
supplement, rather than replace, the symbolic inequalities recorded in the
report.  The multiplication law is an accepted input from OpenAI family 379;
this script does not prove or benchmark that imported theorem.

Run from any directory:
    python3 code/check_exponents.py

Outputs are written to the adjacent artifacts/ directory.  Only figure
generation requires matplotlib; all verification is standard-library Python.
"""

from __future__ import annotations

import csv
import json
from fractions import Fraction as F
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "artifacts"
MU = F(25, 31)
NU = F(161, 320)
OMEGA = F(9, 4)
Q = MU + NU
KAPPA0 = MU * NU / Q
SIGMA = 2 - MU
UPDATE = F(131, 100)


def rho(*weights: F) -> F:
    """Accepted symmetric rectangular multiplication exponent."""
    if len(weights) != 3 or any(t < 0 for t in weights):
        raise ValueError("Expected three nonnegative rational weights")
    x, y, z = sorted(weights, reverse=True)
    if z == 0:
        return x + y
    excess = max(F(0), (x + y) * z - x * y)
    return x + y + excess * excess / (4 * x * y * z)


def panel_rectangle(r: F, c: F) -> F:
    """Upper exponent for n^r selected rows and n^c selected columns.

    The three products respectively construct the requested base panel and
    the left and right local Woodbury panels.  Small inverse materialization
    costs n^(omega*nu).  Using only one side-panel term is incorrect.
    """
    return max(rho(r, MU, c), rho(r, MU, NU),
               rho(NU, MU, c), OMEGA * NU)


def panel_square(kappa: F) -> F:
    """Closed form g(kappa), valid for 0 <= kappa <= 1."""
    if not 0 <= kappa <= 1:
        raise ValueError("kappa must be in [0,1]")
    if kappa <= KAPPA0:
        return Q
    if kappa <= NU:
        return Q + (Q * kappa - MU * NU) ** 2 / (4 * MU * NU * kappa)
    return MU + kappa + kappa * kappa / (4 * MU)


def certificate(kappa: F) -> F:
    """Rank-sensitive certificate exponent f=max(g, omega*kappa)."""
    return max(panel_square(kappa), OMEGA * kappa)


def old_scalar(kappa: F) -> F:
    return Q + 2 * kappa


def old_best(kappa: F) -> F:
    """Documented compact RankLens scalar route or dense rank fallback."""
    return min(old_scalar(kappa), OMEGA)


def enc(x: F) -> dict[str, object]:
    return {"fraction": str(x), "decimal": float(x)}


def verify() -> dict[str, object]:
    assert Q == F(12991, 9920)
    assert KAPPA0 == F(4025, 12991)
    assert SIGMA == F(37, 31)
    assert 0 < KAPPA0 < NU < MU < 1 < 2 * MU

    update_terms = {
        "local_descriptor": Q,
        "macro_rebuild": rho(F(1), F(1), MU) - MU,
        "micro_rebuild": rho(F(1), MU, NU) - NU,
        "small_classical_inverse_amortization": 2 * NU,
    }
    assert update_terms["macro_rebuild"] == UPDATE
    assert update_terms["micro_rebuild"] == F(52297289, 39928000)
    assert max(update_terms.values()) == UPDATE

    assert OMEGA * NU == F(1449, 1280) < Q
    assert rho(KAPPA0, MU, NU) == Q
    assert rho(KAPPA0, MU, KAPPA0) < Q
    assert OMEGA * KAPPA0 < Q
    assert panel_square(MU) == OMEGA * MU
    assert panel_square(F(1)) == F(6561, 3100) < OMEGA
    assert KAPPA0 * Q == F(805, 1984)

    # The one-sided rectangle expression can underestimate the right panel.
    assert panel_rectangle(F(0), NU) > rho(F(0), MU, NU)

    count_square = 0
    for j in range(1001):
        k = F(j, 1000)
        g = panel_square(k)
        assert g == panel_rectangle(k, k)
        assert g == rho(k, MU, max(k, NU))
        if k <= MU:
            assert certificate(k) == g
        else:
            assert certificate(k) == OMEGA * k
        if 0 < k < 1:
            assert certificate(k) < old_best(k)
        count_square += 1

    count_rectangle = 0
    for i in range(41):
        for j in range(41):
            r, c = F(i, 40), F(j, 40)
            # Every additional local multiplication and explicit data size
            # is covered by the four-term rectangle expression.
            e = panel_rectangle(r, c)
            assert e == panel_rectangle(c, r)
            for smaller in [rho(r, NU, NU), rho(r, NU, c),
                            r + c, r + NU, c + NU, 2 * NU,
                            r + MU, c + MU, MU + NU]:
                assert smaller <= e
            if r <= KAPPA0 and c <= KAPPA0:
                assert e == Q
            count_rectangle += 1

    # Symbolic constants in the strict-improvement proof (see text report).
    assert NU / (4 * MU) < 2
    assert 1 < 4 * MU
    assert OMEGA - 2 < Q
    assert panel_square(F(1)) < OMEGA

    selected = [
        ("one_quarter", F(1, 4)),
        ("plateau_endpoint", KAPPA0),
        ("one_half", F(1, 2)),
        ("micro_scale", NU),
        ("macro_scale", MU),
        ("full_dimension", F(1)),
    ]
    rows = []
    for name, k in selected:
        rows.append({
            "name": name, "kappa": enc(k),
            "panel_g": enc(panel_square(k)),
            "certificate_f": enc(certificate(k)),
            "scalar_loop": enc(old_scalar(k)),
            "dense_recomputation": enc(OMEGA),
            "baseline_best": enc(old_best(k)),
            "certificate_exponent_saving": enc(old_best(k) - certificate(k)),
        })

    return {
        "status": "PASS",
        "model": "Exact field operations; exponent slack and polylogarithms omitted",
        "imported_input": "OpenAI family 379 exact rectangular multiplication upper law",
        "constants": {name: enc(value) for name, value in [
            ("mu", MU), ("nu", NU), ("q", Q), ("kappa0", KAPPA0),
            ("sigma", SIGMA), ("update_exponent", UPDATE),
            ("square_mm_exponent", OMEGA),
            ("sandbox_query_at_plateau", KAPPA0 * Q),
            ("sandbox_update_at_plateau", KAPPA0 * UPDATE),
        ]},
        "inherited_update_terms": {k: enc(v) for k, v in update_terms.items()},
        "small_inverse_cost": enc(OMEGA * NU),
        "square_exact_grid_cases": count_square,
        "rectangle_exact_grid_cases": count_rectangle,
        "selected_values": rows,
        "limitations": [
            "Grid checks are finite verification, not a substitute for the symbolic proof.",
            "The imported multiplication theorem is assumed, not proved by this script.",
            "This does not implement or benchmark the fast matrix multiplication circuits.",
            "The baseline is the documented compact RankLens scalar-query route plus its dense fallback, not all possible data structures.",
        ],
    }


PROOF = r"""Exact exponent verification
===========================

All fractions in exponent_checks.json are exact. The script checks 1,001
square-panel parameter values and 1,681 rectangular-panel parameter pairs,
in addition to the identities and inequalities used at the breakpoints.

Model and input
---------------
The numerical claims use the accepted rectangular matrix multiplication law
rho(x,y,z) = x+y + max(0,(x+y)z-xy)^2/(4xyz)
for sorted positive x>=y>=z, extended by x+y when z=0. They are arithmetic
exponents, with arbitrary positive exponent slack. For rank certificates,
the ambient matrix dimension may be replaced by rank cap R up to suppressed
polylogarithmic factors, exactly as in the inherited RankLens projection.

General panel cost
------------------
Let mu=25/31 and nu=161/320. For n^r rows and n^c columns the exponent is

 max{rho(r,mu,c), rho(r,mu,nu), rho(nu,mu,c), (9/4)nu}.

The first three terms form the requested base panel and its left and right
Woodbury side panels. The fourth term materializes and inverts the stored
small LDU factorization. It does not read the small matrix from n-dimensional
base entries. All local matrix products are dominated by these terms because
nu<=mu. The asymmetric expression rho(r,mu,max(c,nu)) alone is not enough:
it omits the potentially more expensive right side panel.

Square panel profile
--------------------
Put q=mu+nu and kappa0=mu*nu/q=4025/12991. The small inverse term is below q.
By monotonicity of matrix multiplication dimensions, for square panels

 g(kappa)=rho(kappa,mu,max(kappa,nu)).

For 0<=kappa<=nu the sorted dimensions are mu,nu,kappa. Thus g=q until
kappa0, followed by q+(q*kappa-mu*nu)^2/(4*mu*nu*kappa). For nu<=kappa<=1,
the expression simplifies to mu+kappa+kappa^2/(4mu). This simplification
also holds for kappa>=mu because 1<2mu. The two expressions agree at nu.

Certificate profile
-------------------
Computing the rank of the O(s)-dimensional certificate contributes s^(9/4),
so f(kappa)=max(g(kappa),9*kappa/4). On kappa<=nu, 9*kappa/4<=9*nu/4<q.
For nu<=kappa<=1,

 g(kappa)-9*kappa/4
   = (kappa-mu)*(kappa-4mu)/(4mu).

It is nonnegative exactly until kappa=mu in this interval. Thus f=g through
mu and f=9*kappa/4 afterward. Omitting this rank-work term would be wrong.

Strict improvement over the specified scalar baseline
------------------------------------------------------
The baseline exponent is h(kappa)=min(q+2*kappa,9/4). For every 0<kappa<1:

1. g(kappa)<=g(1)=6561/3100<9/4 by monotonicity of the rectangular law;
   also 9*kappa/4<9/4. Therefore f(kappa)<9/4.

2. 9*kappa/4<q+2*kappa, since kappa/4<=1/4<q.

3. If 0<kappa<=kappa0, g=q<q+2*kappa.
   If kappa0<=kappa<=nu, then
     0<=q-mu*nu/kappa<=nu,
   so g-q <= kappa*nu/(4mu) < 2*kappa.
   If nu<=kappa<=1, then
     q+2*kappa-g = nu+kappa-kappa^2/(4mu)>0,
   since kappa<=1<4mu.

Together these prove f(kappa)<h(kappa) on the entire open interval, without
relying on a sampled numerical curve. At kappa=0 and kappa=1 the relevant
baseline comparisons tie. This is a comparison to the cited scalar-probe
architecture, not a lower bound against unrestricted data structures.

Reading the plots
-----------------
The grey dashed line is the uncapped scalar loop q+2*kappa. The dotted
horizontal line is dense recomputation 9/4. Their minimum is the operational
baseline. The new certificate curve f includes its local rank computation.
The panel-only curve g does not. The second panel shows the difference
h-f in the exponent; a difference delta means a factor n^delta in the
asymptotic arithmetic bound, up to slack and logarithmic factors.
"""


def write_artifacts(report: dict[str, object]) -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "exponent_checks.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8")
    (OUT / "exponent_proof.txt").write_text(PROOF.lstrip(), encoding="utf-8")
    with (OUT / "exponent_table.csv").open("w", newline="", encoding="utf-8") as out:
        writer = csv.writer(out)
        fields = ["kappa", "panel_g", "certificate_f", "scalar_loop",
                  "dense_recomputation", "baseline_best", "certificate_exponent_saving"]
        writer.writerow(["name"] + [part for field in fields
                                    for part in (field + "_exact", field + "_decimal")])
        for row in report["selected_values"]:
            writer.writerow([row["name"]] + [part for field in fields
                              for part in (row[field]["fraction"], row[field]["decimal"])])


def plot() -> None:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    xs = [F(j, 1000) for j in range(1001)]
    x = [float(v) for v in xs]
    pg = [float(panel_square(v)) for v in xs]
    cf = [float(certificate(v)) for v in xs]
    raw = [float(old_scalar(v)) for v in xs]
    old = [float(old_best(v)) for v in xs]
    savings = [float(old_best(v) - certificate(v)) for v in xs]

    plt.rcParams.update({
        "font.family": "DejaVu Sans", "font.size": 10,
        "axes.titlesize": 11, "axes.labelsize": 10,
        "pdf.fonttype": 42, "ps.fonttype": 42,
        "axes.spines.top": False, "axes.spines.right": False,
    })
    fig, (ax, gap) = plt.subplots(1, 2, figsize=(11.2, 4.7),
                                gridspec_kw={"width_ratios": [1.65, 1]})
    ax.plot(x, raw, color="#777777", linewidth=1.3, linestyle="--",
            label=r"Scalar loop: $q+2\kappa$")
    ax.axhline(float(OMEGA), color="#555555", linewidth=1.3, linestyle=":",
               label=r"Dense rank recomputation: $9/4$")
    ax.plot(x, old, color="#D98E04", linewidth=2.8, label="Best of the two baselines")
    ax.fill_between(x, cf, old, color="#4E79A7", alpha=.10)
    ax.plot(x, pg, color="#168C85", linewidth=2.0, linestyle="-.",
            label=r"Panel only: $g(\kappa)$", zorder=4)
    ax.plot(x, cf, color="#215C9B", linewidth=2.4,
            label=r"Rank certificate: $f(\kappa)$", zorder=3)
    ax.axvline(float(KAPPA0), color="#9AA4AC", linewidth=.9, linestyle=":")
    ax.annotate(r"$\kappa_0\approx0.30983$", (float(KAPPA0), float(Q)),
                xytext=(.35, 1.42), fontsize=9,
                arrowprops={"arrowstyle": "-", "color": "#65717D", "lw": .8})
    ax.set_xlim(0, 1)
    ax.set_ylim(1.22, 3.40)
    ax.set_xlabel(r"Panel / perturbation size $s=n^\kappa$")
    ax.set_ylabel("Arithmetic exponent")
    ax.set_title("(a) Full query cost, including local rank work", loc="left")
    ax.grid(axis="y", alpha=.18)
    ax.legend(loc="upper left", fontsize=8.5, frameon=False)

    gap.plot(x, savings, color="#215C9B", linewidth=2.5)
    gap.fill_between(x, [0] * len(x), savings, color="#4E79A7", alpha=.14)
    gap.axvline(float(KAPPA0), color="#9AA4AC", linewidth=.9, linestyle=":")
    gap.axvline(float(MU), color="#9AA4AC", linewidth=.9, linestyle=":")
    gap.set_xlim(0, 1)
    gap.set_ylim(0, max(savings) * 1.14)
    gap.set_xlabel(r"Perturbation size $s=n^\kappa$")
    gap.set_ylabel(r"Exponent saving $\min(q+2\kappa,9/4)-f(\kappa)$")
    gap.set_title("(b) Saving over the specified baseline", loc="left")
    gap.grid(axis="y", alpha=.18)
    gap.text(float(MU) + .012, .025, r"$\mu$", color="#65717D", fontsize=10)
    gap.text(float(KAPPA0) + .012, .025, r"$\kappa_0$", color="#65717D", fontsize=10)

    fig.suptitle("PanelPatch: panel extraction and sparse rank certificates", x=.075,
                 ha="left", fontsize=14, fontweight="bold", y=.99)
    fig.text(.075, .012,
             "Conditional arithmetic exponents; positive slack and polylogarithms omitted. "
             "Comparison is to the documented compact RankLens scalar route.",
             fontsize=8, color="#4A5560")
    fig.tight_layout(rect=(0, .045, 1, .94), w_pad=2.3)
    fig.savefig(OUT / "exponent_profile.pdf", bbox_inches="tight")
    fig.savefig(OUT / "exponent_profile.png", dpi=200, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    report = verify()
    write_artifacts(report)
    plot()
    print("PASS: exact constants, update bounds, 1001 square cases, 1681 rectangle cases")
    for row in report["selected_values"]:
        print(f"{row['name']:20s} kappa={row['kappa']['decimal']:.9f} "
              f"g={row['panel_g']['decimal']:.9f} "
              f"f={row['certificate_f']['decimal']:.9f} "
              f"baseline={row['baseline_best']['decimal']:.9f}")
    print("Artifacts: " + str(OUT))
