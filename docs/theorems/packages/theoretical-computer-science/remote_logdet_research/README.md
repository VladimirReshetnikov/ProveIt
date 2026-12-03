# One remote coefficient retains the full matrix complexity

Research package, 2 December 2026. Start with `paper.pdf`.

For symmetric or unrestricted real n×n coefficient matrices, the single scalar

    [t^K] log det(I + A_1 t + ... + A_d t^d)

has arithmetic complexity, for K>=3, bounded below by

    Omega(h n^(9/4) + n h log_2(1+K/h)), h=min(d,K),

and above by the same expression with n^(9/4+epsilon) in the first term and polylogarithmic factors in 2+nh. This uses the catalogued exact matrix multiplication exponent and the identical-shape asymptotic sum formula, accepted as instructed. It also holds on every neighborhood of zero symmetric coefficients. The lower bounds for K=1 and K=2 have sharp orders n and n^2, respectively.

The new gradient-degree theorem is independent of those catalog assumptions: for K>d, the gradient map in the d coefficients of a scalar formal logarithm has generic fiber degree binomial(K-1,d). The matrix lower bound uses a periodic scalar background and a third-order mixed jet to embed linearly many independent matrix multiplication tensors.

## Files

- `paper.tex`, `paper.pdf`: full theorem, proofs, scope, examples, bibliography.
- `verify.py`: exact reference tests; slow polynomial operations, symbolic determinant and Groebner basis checks, not the upstream fast algorithms.
- `verification.txt`: actual verification run (691 finite checks).
- `SOURCES.md`: source and novelty audit, including GitHub blob SHAs.
- `requirements.txt`, `Makefile`: reproduction instructions.
- `SHA256SUMS`: integrity manifest.

## Reproduce

Python 3.10+ and SymPy 1.14 (the tested version); pdfLaTeX with standard AMS, Latin Modern, booktabs, geometry, microtype, xcolor and hyperref packages.

```
sha256sum -c SHA256SUMS
python -m pip install -r requirements.txt
make check
make pdf
```

Check original hashes before rebuilding (PDF metadata may differ). The finite checks do not validate upstream theorems or substitute for the mathematical proof. This is a conditional research derivation, not a machine-checked proof, and worldwide publication priority has not been established. The complexity model is exact real arithmetic and scalar comparisons, not bit complexity or numerical approximation. No repository edits were made.
