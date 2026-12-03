# Deterministic matrix-product verification with low-rank errors

Research note, December 2, 2026. Start with `paper.pdf` (9 pages).

## Main contributions

For A (n by p), B (p by n), and claimed C (n by n), with residual rank at most r, a deterministic exact arithmetic verifier uses folded polynomial measurements evaluated via a band of a transformed matrix product. With p = ceil(n^kappa), r = ceil(n^rho), the conditional upper exponent is

    e = max(2, 1-rho + Omega(rho,kappa,rho)),

where Omega is the catalogued exact rectangular exponent. For p=n the law is 2+rho^2/4, strictly below full multiplication for every fixed rho<1. The exponent is optimal for computing the specific folded syndrome and, over R, its single squared-norm scalar certificate, even with comparisons and divisions. It is not proved optimal for arbitrary Boolean decision algorithms under the rank promise, except in the input-size-limited region. The compact syndrome uses 2nr-r^2 complex-linear measurements, the minimum possible dimension; this measurement count and rank detection are classical rank-metric ideas.

## Files and reproduction

- `paper.tex`, `paper.pdf`: full statements, proofs, scope, comparison with earlier work, and open questions.
- `figures/phase.pdf`, `figures/phase.png`: plotted formula, not empirical timings.
- `code/verify.py`: exact rational/integer checks of the detector, compact syndrome, band algorithm, direct-sum restriction, scalar derivative, input-access adversary and exponent calculations.
- `verification.json`: actual audit result (74,857 assertions, all passed).
- `code/figure.py`: regenerate the phase figure (NumPy and matplotlib).
- `sources.md`: source provenance and novelty screen.
- `Makefile`: build targets.
- `SHA256SUMS`: archive payload integrity (excludes itself).

Use `python3 code/verify.py` (standard library only) to rerun the audit. `make pdf` rebuilds the paper using pdfLaTeX; the figure is included, so no plotting dependencies are needed for that target. `make figure` regenerates it. Run `sha256sum -c SHA256SUMS` before modifying the files.

The finite checks do not implement or benchmark the imported fast rectangular multiplication algorithm, independently verify the imported theorems, or certify the universal new proofs. The manuscript proves the new reductions at the human-readable mathematical level. No independent Lean verification, worldwide novelty certification, bit complexity, numerical stability, or unconditional numerical exponent is claimed. No files in the GitHub repository were changed.
