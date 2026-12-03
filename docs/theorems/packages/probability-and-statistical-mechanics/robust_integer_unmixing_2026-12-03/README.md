# Optimal robust integer unmixing

Research note, 3 December 2026.

## Main result

For unknown unimodular integer mixing with diagonal positive source covariance (variance ratio at most κ), exact recovery up to signed column permutation is possible from O(n + κ log(n/δ)) observations even under adaptive adversarial replacement, without independent or Gaussian latent coordinates. For a fixed directional p-moment bound, p ≥ 4, the sharp worst-case contamination scale is κ^(-p/(2(p-2))); for uniformly subgaussian marginals it is 1/(√κ log(eκ)). These scales are matched up to constants for classes with sufficiently large fixed moment constants. Lower bounds on contamination use two explicit distributions with a large common component and identical source variances.

## Files

- `paper.tex`: self-contained LaTeX proof of the robust upper bound and contamination lower bounds; uses the catalog's Gaussian minimax converse for sample optimality.
- `paper.pdf`: compiled paper.
- `verify.py`: standalone finite exact-rational algebraic checks and numerical checks of constants (Python 3, standard library only).
- `verification.txt`: actual run output.
- `SOURCES.md`: provenance and dependency scope.
- `ALGORITHM.md`: pseudocode for the exact-real estimator.

## Reproduction

```
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py
```

The estimator is a finite search, **not** a polynomial-time algorithm. There is no claim of uniform numerical bit complexity for unbounded real observations or arbitrary mixing heights. The proof is not formally verified; finite tests are illustrative. A targeted literature search found related robust covariance and ICA work, but no exhaustive novelty determination was possible. The lower examples are not asserted to have independent or log-concave latent coordinates. No repository changes were made.
