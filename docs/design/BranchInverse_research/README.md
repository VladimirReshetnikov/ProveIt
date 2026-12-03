# BranchInverse

Research manuscript (3 December 2026): exact, fully persistent matrix inversion and determinant maintenance on an arbitrarily branching online version tree.

## Contents

- `paper.tex`, `paper.pdf`: complete mathematical paper, including the checkpoint theorem, hereditary LDU proof, kernel assumptions, complexity comparison, references, and further research questions.
- `branch_inverse.py`: dependency-free Python prototype over prime fields, with immutable version handles and resumable **classical** checkpoint materialization.
- `verify.py`, `verification.txt`: deterministic regression workloads and their recorded results.
- `sources.md`: provenance and scope of imported results.
- `Makefile`: reproduction commands.

## Reproduce

Run `python3 verify.py` in this directory. Compile the paper with `latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex` (standard TeX Live packages). Alternatively, run `make test` and `make paper`.

The stronger time exponent (1+sqrt(3))/2 uses the rectangular law claimed by a local ProveIt paper. The independently sourced square/half-thin upper bounds in the web catalog give the second profile 7/5. These assumptions are not independently verified here. The prototype implements the semantics, not the imported fast multiplication kernels or deterministic low-level memory allocation. Regression tests do not constitute formal verification. The mathematical model is exact fixed-field arithmetic, nonsingular versions, single-entry updates, sequential manager calls, and retention of all versions. No confluent merging, crash durability, or publication priority is claimed.
