# Gaussian parity correlations: sharp rigidity and hidden permanent complexity

Research contribution prepared 2 December 2026.

## Main claims

For a centered Gaussian pair with standard independent coordinates within each block and cross-covariance B, the product of the two sign parities has correlation F(B). The paper proves:

- Sharp maximum of |F(B)| at operator norm at most rho: `(2 arcsin(rho)/pi)^n`, with exactly scaled signed-permutation extremizers when rho > 0.
- Quantitative near-extremizer stability via a symmetric-tensor occupation argument.
- Permanent as the first nonzero homogeneous term, with a positive odd-degree bipartite-multigraph expansion and a uniform order-(n+2) remainder.
- Unconditional #P-hardness of polynomial-bit approximation of a single parity-agreement probability: a one-query strictly positive reduction and an n+1-query reduction with all cross-correlations within a factor of two.
- Conditional superpolynomial lower bounds for bounded-arity scalar C^n circuits regular at independence, from the catalogued AF-V05 permanent bound.
- Exact information and minimax constant-approximation laws; sharp order of parity-only sample complexity; a geometric chamber-volume interpretation.

## Files

- `gaussian_parity.tex` and `gaussian_parity.pdf`: complete mathematical manuscript.
- `code/verify.py`: independent exact rational tests of graph coefficients, tensor-word coefficients, arcsine products, occupation identities and interpolation.
- `verification/checks.json`: recorded results of the executed tests.
- `verification/build.txt`: compilation and page inspection summary.
- `sources/provenance.json`: source file paths, observed Git blob identifiers, and literature-screen scope.
- `review_notes.md`: dependency and proof-scope review.
- `SHA256SUMS`: hashes of distributed artifacts.

## Reproduce

Requires Python 3 (standard library only) and a standard TeX Live installation with pdfLaTeX and the packages listed in the source. From this directory:

```sh
python3 code/verify.py
pdflatex -interaction=nonstopmode -halt-on-error gaussian_parity.tex
pdflatex -interaction=nonstopmode -halt-on-error gaussian_parity.tex
pdflatex -interaction=nonstopmode -halt-on-error gaussian_parity.tex
```

The checks are regression tests on finite examples, not a proof-assistant verification. The paper contains the general mathematical proofs. AF-V05 is accepted as a premise, as requested; the probabilistic and #P-hardness conclusions do not need that premise. Historical priority and publication-level significance have not been independently established. No changes were made to GitHub.
