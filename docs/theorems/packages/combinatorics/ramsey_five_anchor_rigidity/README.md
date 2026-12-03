# Five-anchor rigidity for Euclidean Ramsey sets on a circle

Research note dated 2026-12-02.

## Contents
- `paper.tex` — complete LaTeX manuscript, with proofs and source references.
- `paper.pdf` — compiled manuscript.
- `verify.py` — exact symbolic arithmetic checks for the explicit examples and the five adjugate certificates.
- `verification.txt` — output from executing the script.
- `sources.md` — source inventory and dependency/status notes.
- `SHA256SUMS` — integrity hashes for the deliverable files.

## Reproduction
Run `pdflatex paper.tex` twice (TeX Live with standard AMS, lmodern, geometry, hyperref, and fancyhdr packages). Run `python verify.py` with Python 3 and SymPy installed. The script uses only exact symbolic arithmetic.

## Status
The imported OpenAI family 172 tensor theorem and ProveIt's quadratic-image theorem are assumed as requested. The new deductions are ordinary written mathematical proofs, not a machine-checked Lean proof. The finite symbolic tests do not substitute for proof. The literature comparison is targeted and historical priority remains provisional. No GitHub files were modified.
