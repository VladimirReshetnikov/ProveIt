# A Universal Sharp Binary-Information Contraction Law

Research manuscript, 3 December 2026.

## Result

Let X be n independent fair signs, U a randomized binary summary, and V the observations from independent uses of any binary-input posterior-symmetric channel. Let R=|E[X_1|V_1]| have law mu. In nats, write psi(a)=log(2)-h((1+a)/2). The exact maximal retained information at fixed J=I(U;X) is

    Phi_mu(J) = E[psi(R * psi_inverse(J))].

Every value is attained by an unbiased soft coordinate. The same result holds for observed, potentially dependent reliabilities having identical marginals, provided they are independent of the input and the errors are conditionally independent. The proof uses an information supermodularity identity and a comonotone coupling comparison. Further results include equality classifications for independent nonconstant reliability, a sharp universal two-level deficit coefficient, optimal fixed-capacity channels and recovery of the reliability law from its entire optimal curve.

## Files

- `paper.pdf`: compiled 11-page manuscript, including proofs and citations.
- `paper.tex`: complete editable LaTeX source.
- `verification/check.py`: deterministic-seed numerical regression script.
- `verification/results.json`: results of the actual run (172,580 scalar checks).
- `SOURCE_AUDIT.md`: source provenance, novelty search and dependency disclosure.
- `PROOF_AUDIT.md`: mathematical review and formalization plan; not a Lean proof.
- `requirements.txt`: numerical verification dependency.
- `Makefile`: build and check commands.
- `SHA256SUMS`: file integrity manifest.

## Reproduction

With a normal TeX Live installation, run `make pdf` or twice run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex`. For numerical checks, install `numpy` (tested with 2.3.5) and run `python verification/check.py`. All tests ran successfully in Python 3.13.5. No external data or network is needed to build or test the archive.

## Status

The single substantive imported theorem is the sharp soft-channel theorem from OpenAI family 119.1, accepted as correct as requested. The new deductions are human-readable proofs, not an end-to-end proof-assistant certificate. The numerical results test finite cases only. We did not independently rebuild the imported Lean proof, establish worldwide novelty, or obtain peer review. No repository files were modified.
