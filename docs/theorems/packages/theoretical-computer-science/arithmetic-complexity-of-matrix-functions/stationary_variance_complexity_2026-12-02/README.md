# One stationary variance is as hard as matrix multiplication

Research note, December 2, 2026. Start with `paper.pdf` (complete proof) or edit `paper.tex`.

## Results

Accepting the square matrix multiplication and geometric border-rank statements in ProveIt's `web` catalog (OpenAI family 379.6):

- Continuous time: for a symmetric positive-definite matrix A with unit diagonal and the fixed vector u=e1, the single scalar X[1,1] of AX+XA=uu^T has exact arithmetic exponent 9/4.
- Discrete time: the same exponent holds for the scalar Y[1,1] of Y-AYA=uu^T, with A symmetric, spectral norm below one, and any fixed diagonal rho in (-1,1), including zero.
- The lower bounds hold on every nonempty relatively open subset of the corresponding affine space within the stability domain, with arbitrary shrinking positive-radius neighborhoods of the scalar matrices allowed. They hold for formal rational circuits even with free linear operations and for bounded-arity C^3 scalar computation trees with comparisons.
- At fixed stability margins, polynomially small additive error needs only O(N^2 log N) arithmetic operations, while exact evaluation has exponent 9/4 under the adopted premise.

The central proof finds a nonsingular Cauchy clock kernel in the third mixed derivative of the scalar. The companion-algebra upper algorithm is exact and handles noncyclic input. A finite reference checker exercises the identities and approximate tail bounds, not the asymptotic multiplication backend.

## Contents and reproduction

- `paper.tex`, `paper.pdf`: full mathematical manuscript (LaTeX and compiled PDF).
- `code/verify.py`, `verification.json`: exact rational checks and actual execution output.
- `SOURCES.md`: source blobs, scope and external comparison.
- `PROOF_AUDIT.md`: dependency boundaries, edge cases and proof checks.
- `Makefile`, `requirements.txt`, `SHA256SUMS`: reproducibility and integrity.

Run `python -m pip install -r requirements.txt`, then `make verify`. Run `make pdf` with a standard pdfLaTeX installation to rebuild the PDF. Use `sha256sum -c SHA256SUMS` before regenerating files to check integrity.

## Limitations

This is a candidate new mathematical contribution conditional on the catalogued inputs, not an independent validation of those inputs or a claim of worldwide priority. The proof concerns exact real scalar arithmetic and bounded-arity smooth computation, not bit complexity, floating-point stability, or hardness of numerical approximation. No Lean formalization was produced. The repository was screened selectively, not exhaustively; no repository modifications were made.
