# A sharp inverse-Fisher law for population recovery

Research note, December 3, 2026.

## Contents
- `paper.pdf` — compiled nine-page manuscript.
- `paper.tex` — standalone LaTeX source with linked references.
- `verify.py` — deterministic finite regression checks using SymPy rational arithmetic.
- `verification.json` / `verification.txt` — recorded successful run (1,953 checks).
- `SOURCE_AUDIT.md` — source dependencies and scope of the claims.
- `Makefile` / `requirements.txt` — reproducibility instructions.

## Main contribution
For an identifiable observation channel, let F be the Fisher operator at a strictly positive reference population p0, acting on relative-density perturbations of mean zero. Write v_x for the point-evaluation inverse Fisher variance and B = sum_x p0(x) sqrt(v_x). The local total-variation sample complexity is Theta(B^2 / epsilon^2), with absolute constants, for epsilon <= B / (30 sqrt(2 log(128 N)) sqrt(max_x v_x)). The proof is nonasymptotic and does not require regular asymptotic approximations. In binary product experiments this removes the dimension factors in the previous ProveIt lower bound. For correlated additive channels it yields a spectral characterization and exact minimization of the spectral parameter by comonotone reliability couplings.

## Reproduce
With Python 3 and SymPy 1.14.0 installed, run `python verify.py`. With pdfLaTeX and the packages in the preamble, run `make pdf` (two passes). The tests do not certify the analytic statistical proof or any imported theorem. The main theorem is self-contained; the quantitative hard-deletion-seed application uses the explicitly identified family 122.3 result as a premise. No Lean formalization or exhaustive novelty determination is claimed. No repository modifications were made.
