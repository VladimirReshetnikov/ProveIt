# Equitable spectral designs at every large scale

Research note, December 1, 2026.

## Contents
- `paper.tex` and `paper.pdf`: complete manuscript with proofs, dependencies, references, and further questions.
- `verify.py`: finite reproducible checks (Python 3 + NumPy). The exact 12×12 example, all 4,096 admissible maximal minors, and common-neighbor identities are checked using integer arithmetic. Fourier identities and additional examples use double precision.
- `example_A.csv`, `example_B.csv`: the exact sign and biadjacency matrices.
- `verification.txt`: actual output of the verification script.
- `SHA256SUMS`: checksums of the distributed files.

## Reproduce
Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice. Run `python verify.py` with NumPy installed. The latter regenerates the two CSVs. No external files are required to compile the manuscript or run the checks.

## Status
The all-length two-sided real-ultraflat theorem in OpenAI family 076 is an imported assumption, taken as correct as requested. The note's new deductions are written proofs conditional on that assumption. The exact rank-one design at r=m−1 requires only a Hadamard matrix and is not claimed as new. The full two-sided upstream theorem is not one of the two Lean statements described by the upstream Lean scope note. The four repository inventories were surveyed, but only the ultraflat theorem is needed. No Lean verification of the new deductions, algorithmic convergence rate, or exhaustive novelty review is claimed. Finite tests do not certify the asymptotic theorem.
