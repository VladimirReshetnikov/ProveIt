# Scalar hardness at low displacement rank

Research note dated 2026-12-02. Start with `paper.pdf` (10 pages).

## Main result

Assuming the ProveIt web catalog's claimed square matrix-multiplication exponent `omega=9/4`, the sharp exponent for exact arithmetic computation of the determinant, inverse trace, balanced batched application, or a scalar pairing of that application for an n-by-n Cauchy-like matrix with displacement-generator width r is `n r^(5/4)` up to subpolynomial factors. More precisely, the lower bound is `Omega(n r^(5/4))` and the formal rational upper bound is `O_epsilon(n r^(5/4+epsilon) (1+log n)^K)` for each fixed epsilon > 0. The input matrix is represented by generators, not explicitly stored dense entries.

The lower bound holds for a fixed one-hot second generator and generic fixed rational nodes in separated intervals, even for arbitrary binary C^3 smooth gates on any nonempty real open domain (on the nonsingular locus for the inverse trace). It uses the direct-sum asymptotic sum inequality, a collision degeneration, and mixed-jet extraction. The upper bound uses classical structured multiplication and a fully specified Schur recursion on the generic-pivot locus.

## Files

- `paper.tex`, `paper.pdf`: full proof and references.
- `verify.py`, `verification.json`: exact SymPy checks and the recorded passing output.
- `SOURCES.md`: inspected sources, dependencies and scope of novelty check.
- `PROOF_AUDIT.md`: assumptions, edge cases, and limitations.
- `Makefile`: reproduction commands.
- `SHA256SUMS`: hashes of packaged files.

## Reproduction

Install Python 3 and SymPy (tested with the version printed below) and a standard pdfLaTeX distribution with AMS, Latin Modern, geometry, microtype, booktabs, fancyhdr and hyperref. From this directory:

```sh
sha256sum -c SHA256SUMS
python verify.py
make pdf
```

The reference implementation uses exact dense rational arithmetic to verify the algebraic identities. It does not implement the assumed fast matrix multiplication, measure asymptotic performance, decide high-dimensional border rank, or certify a particular separated node list as good. The proof supplies generic existence of such lists, not a polynomial-time construction or bit-length bound. The upper bound is formal/generic rational arithmetic, not a division-safe algorithm for every singular input; neither numerical approximation nor bit-complexity hardness is claimed. Neither the new proof nor the upstream claim was independently formalized here. The proposed result is a candidate contribution, not a certified worldwide priority claim. No GitHub changes were made.

Tested SymPy version: `1.14.0`.
