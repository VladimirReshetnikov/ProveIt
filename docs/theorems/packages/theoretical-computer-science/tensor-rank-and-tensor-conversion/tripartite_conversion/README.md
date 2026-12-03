# Exact conversion laws for tripartite shared-label tensors

Research note dated 3 December 2026. This package was prepared in response to a request to assume the claims in ProveIt's theorem collection and derive new matrix/tensor results. No changes to the GitHub repository were made.

## Main results

- Exact, field-independent asymptotic restriction rate for all finite direct sums of products of three pairwise identity tensors and a three-way diagonal.
- Sharp factor-two bound on the overestimate by all singleton flattenings; a family with identical flattening ranks approaches this gap. For a single-summand source the sharp factor is 9/8.
- Explicit signed support criterion for single-summand resources, with an irreducible quartic example.
- Polynomial-time approximation scheme for succinct binary dimensions and explicitly listed summands, with polynomial dependence on inverse accuracy.

## Files

- `paper.tex` — complete LaTeX manuscript, including references and proofs.
- `paper.pdf` — compiled manuscript.
- `verify.py` — rational profile checks, exact modular irreducibility certificate, exact root isolation, matching cut ranks, and exploratory numerical grid calculations.
- `verification.txt` — output from the verification script.
- `requirements.txt` — Python dependency for the modular polynomial calculation.

## Reproduction

Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice. For the checks, use Python 3 with SymPy installed, then run `python verify.py`. The exact checks use rational/integer arithmetic; the final numerical grid checks use floating-point arithmetic and are not certified continuum optimizations. The paper gives a proof of a certified approximation algorithm rather than a certified implementation of it.

## Assumptions and novelty boundaries

The key imported input is the exact rectangular matrix-multiplication asymptotic rank formula, as used in ProveIt's `asymptotic_sum_formula` package (Theorems A and B). The paper also uses the classical asymptotic spectrum preorder theorem and log-star-convexity of the three-party wire profile. The recent independent full-profile theorem of H. Zhou (arXiv:2611.38525v1, Theorem 4.19) is discussed and credited. Both `docs/theorems` and `docs/theorems/web` were inspected, including the catalog indices and selected relevant papers; this was not an exhaustive proof audit of all entries. The geometric spectral region and the matrix multiplication exponent themselves are not claimed as new. The proposed new contribution is the conversion-rate classification and its quantitative consequences. Publication priority and the correctness of the imported claims have not been independently established; no Lean formalization was attempted. The result is for asymptotic exact local linear restrictions, not efficient construction of the maps, numerical approximation of the tensors, or deterministic LOCC.
