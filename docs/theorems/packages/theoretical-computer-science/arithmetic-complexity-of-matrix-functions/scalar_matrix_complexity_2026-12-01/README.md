# One scalar retains matrix-multiplication cost

**Start with paper.pdf.** This package contains a complete research manuscript, its LaTeX sources, exact reference code, recorded verification, a reproducible figure, and source/proof/novelty audits.

Prepared for Vladimir Reshetnikov on 1 December 2026. The ProveIt source snapshot is `84212edfe024cdd2fc755feff6429e866edf877b`. All claimed upstream results are accepted as requested; the new transfer arguments are proved in the manuscript.

## Result 1: sharp banded scalar complexity

Let A be an n by n real symmetric matrix with half-bandwidth b, fixed diagonal one, and `||A-I||_2 < eta < 1`, where `1 <= b <= n-1`. Each exact scalar target

- det(A),
- log det(A),
- det(A)^(-1/2), or
- trace(A^(-1))

requires `Omega_a(n b^(omega-1))` operations in finite computation trees with arbitrary bounded-arity C^3 scalar primitives and comparisons. For each fixed epsilon > 0, classical block algorithms achieve `O_epsilon(n b^(omega-1+epsilon))`. The lower constant is independent of eta, even if eta shrinks with the dimensions.

Accepting the catalog's `omega = 9/4` gives the sharp bandwidth exponent `n b^(5/4)`, hence `1 + 5 beta / 4` when `b = n^(beta+o(1))`. The fixed-diagonal bandwidth-zero case is intentionally excluded. The symbolic-omega transfer is proved independently of the numerical catalog claim.

## Result 2: sharp rectangular Gram complexity

Let X be N by r, `N >= 2`, `1 <= r <= N`, and put G = I + X^T X. Define

`F(N,r) = N r exp((ln r)^2 / (4 ln N))`.

Accepting the full rectangular asymptotic-rank/exponent formula, each of the four scalar targets above for G, and the quartic scalar

`Phi(X) = sum_(j,l) (sum_i X_(i,j) X_(i,l))^2`,

has lower bound `Omega_a(F(N,r))` and upper bound `O_epsilon(F(N,r) N^epsilon)`. The lower bound holds on every positive-radius operator-norm or Frobenius-norm ball of data matrices. The input is the factor X, with its independent entries.

For `r = N^(rho+o(1)) <= N`, the optimal exponent is `1 + rho + rho^2/4`. With `r = sqrt(N)`, this is `25/16`, while the input has `N^(3/2)` entries. The same law applies to the implicit low-rank perturbation `I_N + X X^T` and to ridge effective dimension. For subpolynomial growing r, rho = 0 means exponent one, not a uniform literal O(N) bound.

## Result 3: a general sparse-pattern obstruction

Disjoint complete tripartite subgraphs in the permitted sparsity pattern yield a lower bound by the border rank of the corresponding direct sum of rectangular matrix multiplication tensors. The accepted exact asymptotic sum formula gives the explicit shape-sensitive version. This is a lower-bound framework; matching upper bounds are not claimed for every sparse pattern.

## Proof mechanism and scope

The proof extracts matrix products from the third derivative of one scalar output. An eight-dimensional jet algebra converts bounded-arity smooth computations into ordinary arithmetic circuits with constant overhead. Reverse differentiation and bilinearization bound the tensor rank. Open execution cells and a border-rank limit handle comparisons and paths with intermediate singularities at the identity. A nonzero but arbitrarily small data base point is essential for the Gram theorem.

The fast banded upper bound, dense determinant reductions, automatic differentiation, and asymptotic sum inequality are classical. The proposed contributions are the matching scalar bandwidth lower bound, its smooth-computation and conditioning guarantees, and the sharp rectangular Gram law. The source audit did not establish worldwide historical priority. A separate minimal-transversal candidate was rejected after an exact predecessor was found; it is not presented as a new result here.

These are exact real scalar-operation results, not approximation or unrestricted bit-complexity lower bounds. No proof-assistant verification or implementation of the upstream fast multiplication algorithms is claimed. Independent agent reviews are recorded as mathematical checks, not as external peer review.

## Files

| File or directory | Purpose |
| --- | --- |
| `paper.pdf` | Complete compiled manuscript |
| `paper.tex`, `gram_section.tex` | Editable LaTeX sources |
| `code/reference.py` | Exact jet arithmetic and reference block algorithms |
| `code/verify.py` | Exact finite checks against independent constructions |
| `verification.json` | Actual recorded verification output |
| `figures/`, `code/make_figure.py` | Exponent figure and its generator |
| `provenance/source_manifest.json` | Pinned source URLs and dependency boundaries |
| `provenance/research_audit.md` | Proof review, novelty screen, and rejected candidate |
| `build_review.json` | Compilation and PDF inspection record |
| `Makefile` | Reproduction commands |
| `SHA256SUMS` | Archive integrity checks |

## Reproduce

Python 3.10+ standard library suffices for all exact checks. Plotting additionally uses NumPy and matplotlib; its generated figure is already included. A standard pdfLaTeX installation with the packages listed in `paper.tex` rebuilds the manuscript.

```sh
python3 code/verify.py
make pdf
# Optional figure regeneration:
python3 code/make_figure.py
# Verify packaged file integrity before regenerating anything:
sha256sum -c SHA256SUMS
```

The reference backend uses ordinary dense multiplication and exact fractions. Its runtime is not a benchmark of the adopted fast matrix multiplication results. The mathematical proofs establish the asymptotic claims; the finite checks exercise the identities, edge cases, and implementation.
