# Exponential SDP lower bounds for matching on a line and a one-unit transition for Euclidean TSP

Research note, December 1, 2026.

## Contents

- `paper.pdf` — compiled mathematical manuscript with complete transfer proofs.
- `paper.tex` — self-contained LaTeX source (bibliography included).
- `verify.py` — exact finite verification of all geometric and combinatorial identities used in the two transfers.
- `verification.txt` — actual output of running `verify.py`.
- `sources.md` — provenance of the assumed PSD-rank input, including exact Git blob identifiers and the related-work comparison.
- `Makefile` — commands for building the PDF and rerunning checks.

## Main results

For sufficiently large even N, a single cost-independent real affine SDP relaxation containing all perfect matchings requires exponential matrix order to approximate minimum-weight matching on distinct points of a line, even with a permitted factor exponential in N. The hard objectives are relabelings of one fixed set of integers. The manuscript gives a finite transfer for every integer approximation factor and derives an exponential-factor regime from the explicit error bound in the source proof.

For N divisible by four, a family of Euclidean TSP objectives with distances 3, 4, and 5 has a one-unit additive threshold: exponential SDP order below one by a fixed or suitable exponentially small amount, but a quadratic LP at one.

## Build and test

```sh
make
make check
```

Requires a normal LaTeX installation with `pdflatex`, AMS packages, `lmodern`, `microtype`, `geometry`, `booktabs`, `enumitem`, `hyperref`, and Python 3.10+ (standard library only). The PDF is already compiled. Verification uses exact integers and `fractions.Fraction`.

## Status and limitations

The proof assumes the correctness of the OpenAI Math Release source theorem as requested; the growing-factor and near-threshold assertions additionally use its quantitative internal proof estimates. The finite reductions are proved in the manuscript, and the accompanying code is an independent sanity check on small instances, not an asymptotic proof or Lean formalization. The external repository's Lean coverage is narrower than the exponential positive-shift claim.

These are bounds on common formulations with a fixed feasible region and affine output map, not on running time or objective-dependent algorithms. The exact matching problem on a line is easy by sorting. A targeted literature search found earlier constant-factor metric matching SDP lower bounds and exact TSP lower bounds; the report credits both. It does not certify firstness or claim a solution of another named conjecture. The other two requested repositories were surveyed at README level; no result from them is necessary here.
