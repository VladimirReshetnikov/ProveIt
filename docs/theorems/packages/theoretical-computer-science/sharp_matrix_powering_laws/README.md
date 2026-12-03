# Sharp rank–exponent tradeoffs for matrix powering

Research package, 2 December 2026. Start with `paper.pdf` (8 pages).

## Main results

For rank parameter `r = Theta(n^alpha)`, exponent bit length `L = n^(beta+o(1))`, fixed real `lambda >= 0` and integer `k >= 2`, the optimal exact real-arithmetic complexity exponents of powering `A = lambda I + U V` are

- dense output: `max(D(alpha), alpha + beta)`;
- canonical factored output: `max(C(alpha), alpha + beta)`;

where `D(alpha) = 2` up to `alpha = 1/2`, and `1 + alpha + 1/(4 alpha)` thereafter; `C(alpha) = 1 + alpha + alpha^2/4`. The canonical factor is `W = U h_k(VU)` with `h_k(z) = ((lambda+z)^k-lambda^k)/z` as a polynomial. The laws persist for Gram factors `V = U^T`, including positive-definite matrices arbitrarily close to the identity. Ordinary dense powering has optimal exponent `max(9/4, 1+beta)`, also on a positive-definite neighborhood of the identity.

The results are conditional on the exact rectangular matrix multiplication theorem in ProveIt's web catalog; the mathematical deductions in the paper do not require the catalogued SAT claims. The Frobenius upper bound and the elementary low-rank identity are classical. The contribution is the joint matching lower bounds, canonical/dense distinction and positive-definite transfer, not a new general-purpose multiplication algorithm. Priority beyond the focused search is not certified. The canonical factor theorem does not cover arbitrary equivalent low-rank factorizations. No bit-complexity, numerical approximation or formal Lean verification is claimed.

## Files and reproduction

- `paper.tex`, `paper.pdf`: proof manuscript.
- `verify.py`, `verification.txt`: exact finite reference tests and actual run output. The code implements the mixed-jet algebra, matrix identities, companion modular powering and rational exponent checks, not the asymptotic multiplication or Frobenius algorithms.
- `SOURCES.md`: inspected paths, upstream pins and related literature.
- `Makefile`: build and test.
- `SHA256SUMS`: integrity manifest.

Python 3 standard library only; PDF rebuild requires pdfLaTeX with common AMS, geometry, Latin Modern, microtype, xcolor and hyperref packages.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

No repository files have been modified. The finite checks are not a substitute for the proofs.
