# The affine-defect law for matrix functions on fixed spectral orbits

Research note, December 3, 2026. Start with `paper.pdf` (complete proof, references, limitations, and research questions).

For a symmetric matrix with known distinct eigenvalues and multiplicities, and known values of a scalar function on that spectrum, define `d = min_{a,b} rank(f(A)-aA-bI)`. For a subpolynomial number of distinct eigenvalues, put `r = limsup log_n(max(1,d))`. The paper proves, relative to the usual rectangular arithmetic exponent, that:

- Global exact Las Vegas real-arithmetic complexity and deterministic generic/local complexity have exponent `omega(1,1,r)`; the lower bound applies on every nonempty relatively open subdomain and even to bounded-arity C² scalar gates and comparisons. Randomized lower bounds use discrete random bits and worst-case expected cost.
- Assuming the catalogued exact rectangular exponent, this is 2 for `r <= 1/2`, and `1+r+1/(4r)` thereafter.
- For three distinct eigenvalues, any noncollinear function-value triple has defect equal to the smallest eigenspace multiplicity. Thus inversion, powers other than 0 and 1 (on positive spectra), square roots and single-eigenspace projectors retain exponent 9/4 for three macroscopic eigenspaces, including spectra converging arbitrarily quickly to the identity. Scalar spectral function values are supplied; no computation of general real powers as scalar primitives is implied.
- The mixed-jet lower-bound gadget is unconditional; two orthogonal-rotation paths cancel the input mixed derivative while the output mixed derivative encodes arbitrary rectangular matrix multiplication. A certified exact low-rank sketch gives the matching upper bound. The numeric evaluation of the exponent uses the requested assumed input.

## Files

| File | Description |
|---|---|
| `paper.tex`, `paper.pdf` | Full mathematical manuscript (LaTeX and compiled PDF) |
| `verify.py`, `verification.json` | Exact standard-library Fraction regression suite and actual output (3,109 passing assertions) |
| `SOURCES.md` | Source paths, blob hashes, precise premise and comparison scope |
| `PROOF_AUDIT.md` | Proof-critical checks and explicit limitations |
| `Makefile`, `SHA256SUMS` | Reproduction and integrity |

Run `sha256sum -c SHA256SUMS` before rebuilding, `python3 verify.py` to repeat the finite checks, and `make pdf` with pdfLaTeX and standard AMS, Latin Modern, geometry, microtype, booktabs, enumitem, xcolor, and hyperref packages. The verifier uses ordinary exact arithmetic and does not implement the assumed fast multiplication algorithms. PDF metadata may differ on rebuilding.

## Scope

The paper distinguishes exact dense output from a single entry, trace, or numerical approximation. Deterministic worst-case exact real arithmetic on the entire orbit at the same exponent remains open in this note. The result is a candidate new contribution, not a certified historical first or a proof of a named prior open conjecture. No Lean formalization, independent peer review, or verification of the imported matrix exponent is claimed. No repository files were modified.
