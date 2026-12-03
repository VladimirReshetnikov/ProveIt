# One determinant coefficient retains two complexity scales

**Date:** 2026-12-02. This is a research derivation under the requested assumption that the ProveIt catalog results are correct.

## Contents

- `paper.tex` / `paper.pdf`: 8-page theorem statement, proof, sharp logarithmic crossover, heterogeneous batch result, anisotropic extension, cyclic rank law, assumptions and references.
- `verify.py` / `verification.json`: exact modular checks of the symmetric determinant derivative gadget, batch behavior, Newton/Jacobi determinant computation, and chirp identity. No external Python dependencies.
- `source_manifest.json`: exact Git blob SHAs of the relevant catalog files inspected; use the recorded paths or fetch by SHA for reproducibility.
- `Makefile`: build and verify.

## Reproduction

Run `python3 verify.py` (Python 3.10+), and `make pdf` with a standard TeX Live installation. The script uses a fixed seed and prime 1009. It uses naive polynomial arithmetic, not the hypothetical fast algorithms. The checks are not proofs of the imported asymptotic results or of global novelty.

## Main claim

For a single coefficient of the determinant of a block-diagonal matrix polynomial, with symmetric blocks of sizes n_j >= 3, identity constant terms, degree at most d >= 3 and arbitrarily small fixed spectral distance from identity on [-1,1], the gate complexity is bounded below by a universal constant times

    d sum_j n_j^(9/4) + d sqrt(log d) sum_j n_j^2.

For every epsilon > 0, it is bounded above by a constant times

    d sum_j n_j^(9/4+epsilon) + d (1+log d)^(1/2+epsilon) sum_j n_j^2.

In equal-size blocks n=(log d)^(beta+o(1)), the exponent after dividing by J*d is max(9*beta/4, 2*beta+1/2). The crossover is beta=2. The bounds are uniform in J, even when one circuit mixes the independent blocks.

The square exponent and Fourier exponent are imported from the web catalog. The heterogeneous rectangular asymptotic rank formula is imported from the main research packages. The result refines, rather than replaces or claims priority over, the classical polynomial-determinant coefficient reduction of Giorgi, Jeannerod and Villard (ISSAC 2003). No independent peer review, comprehensive novelty search, uniform bit-complexity result, or Lean formalization is claimed. The repository was read, not modified.
