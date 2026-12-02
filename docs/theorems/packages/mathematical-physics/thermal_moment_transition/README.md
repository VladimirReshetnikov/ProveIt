# Computable thermal equilibrium with halting-complete moments

Research note, 2026-12-01. The archive proves a source-dependent realization theorem and its consequences; it does not certify historical priority or independently verify the source arithmetic theorem.

## Contents

- `paper.tex`, `paper.pdf`: complete human-readable proofs of the moment hierarchy, the response-derivative theorem, the trace-class computability separation, and the exact left-c.e. excess-moment realization.
- `code/verify.py`: standard-library Python implementation of a sparse polynomial residual compiler, with exact rational diagnostics for the stage-clock cancellation, separated digits, excess-moment telescoping, and a small explicit example.
- `verification.json`: actual output of the diagnostics.
- `sources.md`: inspected primary source paths, blob IDs, and limited novelty comparison.
- `build.sh`: compile the PDF and run the diagnostic code.
- `SHA256SUMS`: integrity hashes for delivered files.

The universal Hamiltonian depends on the existential single-fold representation theorem (OpenAI family 242); its numerical coefficient list and mode count are not supplied by that source. The compiler works with a supplied polynomial; the test polynomial is a nonuniversal decidable example. No new machine-checked proof is claimed. The degree five refers to number operators, not word degree in creation and annihilation operators. All computability statements refer to arbitrary certified accuracy, not efficiency or a physical measurement protocol.

Rebuild with a standard TeX Live installation and Python 3.10 or later: `bash build.sh`.
