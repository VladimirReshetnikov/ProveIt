# Exact inference is hard arbitrarily close to a Gaussian

Research note, 1 December 2026.

## Main results

* An explicit even analytic density in dimension n+1, with globally bounded density ratio to a known Gaussian and Hessian between I and (1+beta)I, encodes the permanent of any bounded real n-by-n matrix in its Gaussian-relative partition function. A single specified coordinate variance can also encode the permanent in this same family.
* For any positive integer k, a second density has exactly known normalizer and exactly Gaussian joint moments of every total degree below 2k. The first n coordinates are jointly Gaussian. For k >= 2, the whole unscaled law is exactly isotropic. Its 2k-th moment in the last coordinate is an affine encoding of the permanent. It has a pointwise density-ratio deviation at most beta/(1024 n^2) and can be sampled by idealized exact-real rejection sampling with expected proposals 1+beta/(1024 n^2).
* Exact evaluation and evaluation to explicit polynomial-bit precision are #P-hard on binary matrices without relying on the recent lower bounds. Accepting AF-V01/02/05 gives n^{Omega((log n)^{1/3})} arithmetic lower bounds and, for the polynomial targets, border lower bounds. Accepting the separate numerical anti-concentration result in ProveIt also gives precision-uniform randomized arithmetic decision-program lower bounds.

## Files

- `paper.tex`: complete human-readable LaTeX proof with citations and explicit constants.
- `paper.pdf`: compiled 11-page manuscript.
- `verify.py`: exact rational consistency checks and optional numerical Hessian tests.
- `checks.json`: recorded output from running the checks.
- `sources.json`: provenance and accepted inputs, including web catalog entries.
- `audit.txt`: verification, prior-art comparison, and limitations.
- `Makefile`: repeatable build and checks.
- `SHA256SUMS.txt`: integrity manifest for the delivered files.

## Reproduce

Run `python3 verify.py` (standard library; NumPy is optional for the numerical Hessian test). Run `make pdf` with a standard TeX Live installation, or run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` three times. No external files or network access are needed to build the paper.

The finite computations are supplemental; the global curvature and identities are established by the analytic proof. No new Lean verification or independent validation of the accepted repository results is claimed. The exact-real lower bounds do not apply to programs with arbitrary transcendental primitives. The randomized precision-uniform lower bound does not give a practical error threshold. #P-hardness is not a proved Boolean runtime lower bound. The selected topic is a candidate new theorem package, not a certified historical breakthrough.
