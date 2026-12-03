# The spectral-trace law for noisy population recovery

Research extension, December 2, 2026.

## Main results

Let `J_i` be the second moment of the posterior sign score under the equal mixture of the two known output laws of coordinate `i`. The original ProveIt deletion-population paper established a parity-testing law and learning bounds with homogeneous exponential bases `1/J` and `1+2/J`.

This note proves a sharper minimax learning theorem in total variation. For `0 < eps <= 1/(100 sqrt(k))`, the sample complexity for learning populations whose density is between 1/2 and 3/2 relative to the uniform population is between

```
c (prod_i(1+1/J_i)-1) / ((k+1) eps^2)
C (prod_i(1+1/J_i)-1) / eps^2
```

up to integer rounding of the upper bound. For zero third score moments the same upper bound holds for all populations. For homogeneous discrimination strengths the lower-bound denominator `k+1` improves to `sqrt(k)`. In particular, symmetric homogeneous channels have the exact exponential base `1+1/J`, uniformly even for `J` varying with `k`.

At any `0 < eps <= 1/32`, a bounded sign packing gives the heterogeneous lower bound `c eps^(-2) prod_i max(1/J_i, 4/(1+J_i))`. In the strongly noisy symmetric regime `sum_i J_i=O(1)`, the parity lower bound and the spectral upper bound match to constant factors even at fixed accuracy. A swapped-pair construction realizes that regime for hard deletion seeds, conditional on OpenAI family 122.3.

## Artifacts

- `paper.tex`, `paper.pdf`: complete mathematical statement, proofs, comparisons, examples, and scope.
- `verify.py`, `verification.txt`: deterministic finite checks of the exact rational identities and bounds, with recorded output (13,950 assertions passed).
- `SOURCES.md`: repository paths, retrieved blob IDs, conditional dependencies and literature screen.
- `Makefile`: reproducible PDF build and verification targets.
- `SHA256SUMS`: integrity manifest for the original payload, excluding itself.

## Reproduction

Python 3.10+ (standard library only) and pdfLaTeX with common AMS and Latin Modern packages suffice. No internet access is required to reproduce these checks or compile the note.

```sh
sha256sum -c SHA256SUMS
make test
make pdf
```

The finite checks are not an independent verification of the imported trace theorems or a proof of the Gaussian-packing argument. The main product-channel results are unconditional, in the ordinary mathematical sense. Only the existence of quantitatively hard growing deletion seeds and the contextual quasipolynomial-decoder observation use the corresponding catalogued claims. No Lean formalization, independent peer review, or certification of worldwide novelty is supplied. Matching upper bounds for deletion groups require the revealed block boundaries; the lower bounds also hold after hiding them. The general fixed-accuracy case and asymmetric global high-accuracy case are not completely resolved. No repository files were modified.
