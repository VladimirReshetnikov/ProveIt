# Global spectral hardness invisible to every proper block spectrum

Research note, December 3, 2026.

## Read first

`paper.pdf` contains the theorem, complete mathematical proof, comparison with the ProveIt catalog, and the exact scope of the assumptions. `paper.tex` is its full LaTeX source.

For every fixed number of blocks `k >= 3`, the paper constructs dense, positive definite correlation matrices with positive entries, fixed row sum, and arbitrarily small distance to identity. Every proper principal block submatrix is orthogonally similar to a fixed reference matrix. Nevertheless each characteristic coefficient `e_j` for `j >= k`, including the determinant, and each power trace `tr(A^ell)` for `ell >= k`, is as hard as matrix multiplication in the stated exact smooth scalar model. The first `k-1` coefficients and power traces are constants. The optimal exponent is `9/4` (up to arbitrary exponent slack in the upper bound), conditional on the accepted OpenAI family 379.6 matrix multiplication result. The power-trace upper bound is for polynomially bounded powers. The finite lower bound applies to any relatively open subset of the promise manifold and is uniform in the closeness radius.

## Files and reproduction

- `paper.tex`, `paper.pdf`: research manuscript.
- `verify.py`, `verification.json`: exact rational checks, recorded run with 235 passing checks; uses SymPy.
- `SOURCES.md`: inspected source paths and dependency/novelty notes.
- `PROOF_AUDIT.md`: proof-critical identities, model boundaries, checks.
- `Makefile`, `requirements.txt`, `SHA256SUMS`: reproduction and integrity.

Run `python -m pip install -r requirements.txt` if SymPy is not already installed, then `make verify` and `make pdf`. Verify archive integrity with `sha256sum -c SHA256SUMS` before regenerating files. LaTeX uses standard AMS, Latin Modern, geometry, microtype, booktabs, enumitem, hyperref and fancyhdr packages.

The mathematical proof and finite checks do not independently prove the assumed matrix multiplication exponent, and do not establish bit-complexity or numerical approximation lower bounds. Neither the new argument nor the imported result was Lean-formalized here. Novelty is a proposed contribution after a targeted catalog/literature comparison, not a certified world-first. No files were changed on GitHub.
