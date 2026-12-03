# A Poisson–Gumbel–Gaussian transition in repeated arithmetic covering arrays

Research note, December 3, 2026. The new probability theorem is proved in `paper.tex` and compiled as `paper.pdf`. Its arithmetic application takes the ProveIt finite-prime sampling theorem as an accepted input; limits in field height and family size are iterated. Historical priority is not certified and no Lean proof is supplied.

## Contents
- `paper.tex`, `paper.pdf`: complete theorem statements and proofs (8 pages).
- `verify.py`: deterministic numerical diagnostics for Poisson tails, joint-tail ratios, centering, mixed-Poisson moments and overlap constants.
- `finite_shock_checks.csv`, `gaussian_shock_checks.csv`: diagnostic tables. These use synthetic parameters to test asymptotic formulas; they are not samples of actual fields or actual covering arrays.
- `verification.txt`: output of the executed diagnostic script.
- `sources.md`: source paths, blobs, and limited priority check.

## Reproduction
Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice (standard TeX Live packages). Run `python verify.py` with NumPy and SciPy installed to regenerate both CSVs. The numerical checks are not needed for the mathematical proof.
