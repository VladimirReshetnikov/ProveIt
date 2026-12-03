# Sharp Rank-Sensitive Matrix Residual Correction

Research note, 3 December 2026. The paper derives exact arithmetic exponents from the rectangular matrix-multiplication law in the ProveIt web theorem catalog, as stipulated by the request.

## Contents

- `paper.tex`: complete LaTeX source, including proofs, source citations, limitations, and research questions.
- `paper.pdf`: compiled 13-page paper.
- `check.py`: dependency-free Python 3 implementation for exact rational small-instance checks, using schoolbook primitives.
- `check-results.json`: recorded successful test run.
- `exponents.csv`: comparison of the earlier folded-syndrome bound and the new square and compressed/dense exponent curves.
- `sources.md`: inspected source inventory and imported premise.

## Reproduce

Run `python3 check.py` from this directory. This regenerates the JSON and CSV. For the paper, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice with a standard TeX Live installation (AMS, Latin Modern, mathtools, booktabs, microtype, enumitem, xcolor, geometry and hyperref).

## Scope

The new exponent theorems use exact unit-cost rational arithmetic with arbitrary integer inputs (also rational numerator/denominator pairs). The square correction exponent is 2 up to rank n^(1/2), then 1+rho+1/(4rho) through rho=1. The general dense law holds for a fixed sum of heterogeneous matrix chains minus a dense matrix; the compressed law requires that the promised rank budget not exceed any chain bottleneck. No bit-complexity, numerical-stability, or deterministic unrestricted-real claim is made. The input premise is accepted, not independently verified. The tests are small-case sanity checks, not formal proof certification or fast-algorithm benchmarks. Novelty is assessed relative to the inspected sources, not an exhaustive priority search.
