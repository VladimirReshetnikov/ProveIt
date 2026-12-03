# Sharp arithmetic complexity of log-determinant curvature

Research note, 2 December 2026. Start with `paper.pdf` (11 pages).

Let M be n-by-n real positive definite, and let A_i be r symmetric directions supplied as inputs. For r=ceil(n^rho), put H_ij=tr(M^{-1}A_iM^{-1}A_j). Assuming the catalogued exact rectangular matrix multiplication law, the optimal exact arithmetic exponents are:

| Task | Exponent |
| --- | --- |
| trace H | a = 2+rho+1/[4(1+rho)] |
| full H | max(a,g), where g=2+rho+rho^2/8 for rho<=4 and 2rho thereafter |
| trace H^k, fixed k>=2 | max(a,d), where d=2+rho+rho^2/8 for rho<=2 and 2+rho+1/rho thereafter |
| H v | max(9/4,2+rho) |

Upper bounds hold with arbitrary positive exponent slack; matching lower bounds hold even on any nonempty open input neighborhood for fixed bounded-arity smooth circuits of sufficient differentiability. The trace inverse-action lower bound uses a cubic jet of one scalar to recover a wide matrix product; a constant anchor lets every fixed higher spectral moment recover that obstruction. The rectangular quartic Gram exponent at a fixed metric is already present in the catalog; the paper gives an alternative proof and extends it to varying slack and higher moments. Classical Hessian batching is also known. The new exact joint phase laws should be understood as conditional research results, not an independently certified world-priority breakthrough.

## Package contents and reproduction

- `paper.tex`, `paper.pdf`: manuscript, full proofs, references, limitations, further questions.
- `verify.py`, `verification.txt`: exact rational finite tests of exponents, normalization jets, the cubic encoding, anchor interpolation, quartic derivative, matrix-free action, and dual Gram identities. Uses ordinary matrix products and standard Python only. No speed benchmark or formal proof assistant verification.
- `SOURCES.md`: source paths, inspected blob IDs, prior-art boundaries and assumptions.
- `Makefile`: build and check.
- `SHA256SUMS`: checksums of the delivered files.

Run `sha256sum -c SHA256SUMS` before rebuilding, then `make` (requires Python 3.8+ and standard TeX Live with AMS, Latin Modern, microtype, xcolor, hyperref, geometry, booktabs). The finite checks do not verify the imported exponent or prove asymptotic estimates.
