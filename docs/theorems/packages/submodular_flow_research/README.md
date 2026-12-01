# Approximate counting and sampling of optimal integral submodular flows

Research note, 1 December 2026.

## Contents
- `paper.tex`: complete LaTeX manuscript with numbered theorems and proofs.
- `paper.pdf`: compiled manuscript.
- `verify_small.py`: deterministic finite exhaustive sanity checks (Python 3 standard library only).
- `verification.txt`: actual output from executing the checks.
- `source_audit.md`: provenance, scope and dependency record.
- `SHA256SUMS`: hashes of all preceding files.

## Reproduce
Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice to regenerate the PDF. Run `python3 verify_small.py` to reproduce the finite checks. `sha256sum -c SHA256SUMS` checks the delivered snapshots (a rebuilt PDF may have different metadata).

The research note is conditional on the binary-capacity common-integer-polymatroid-base FPRAS of OpenAI result family 114, accepted as a premise per the request. The explicit mathematical reductions are proved in the paper; the finite checks do not verify the imported theorem, implement its algorithm, or constitute a formal proof. The no-FPRAS-unless-RP=NP result uses only classical NP-completeness. The novelty claim is deliberately limited to a candidate research extension, not an established priority claim.
