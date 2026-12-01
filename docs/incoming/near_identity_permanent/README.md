# Permanent Hardness Arbitrarily Close to the Identity

Research note, 1 December 2026.

## Main result

The permanent restricted to an explicit affine family of symmetric, positive definite, strictly entrywise-positive doubly stochastic matrices of constant diagonal retains the superpolynomial circuit lower bound of the generic permanent, assuming OpenAI's 24 November 2026 theorem. The matrices are arbitrarily close to the identity. Their permanent is approximated by a single input-independent constant to relative error at most 18 r^2. Exact evaluation and a specified high-precision approximation task are #P-hard without the imported 2026 theorem.

## Contents

- `paper.tex`, `paper.pdf`: complete eight-page mathematical note, including border reduction and explicit bit precision.
- `verify.py`: exact rational regression suite; Python standard library only.
- `verification.txt`: actual test output.
- `sources.md`: provenance, related work and limitations.
- `Makefile`: regenerate the PDF and check the construction.
- `SHA256SUMS`: integrity hashes of the deliverables.

## Reproduce

Run `python3 verify.py` and `make paper.pdf` (pdfLaTeX with standard AMS, lmodern, geometry, microtype, hyperref and xcolor packages). No network required. The tests are finite regression checks, not a Lean formalization or a recheck of the imported theorem. Historical priority and breakthrough status are not independently certified.
