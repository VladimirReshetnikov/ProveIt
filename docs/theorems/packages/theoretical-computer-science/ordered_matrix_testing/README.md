# Exponential adaptivity gaps in ordered matrix property testing

December 1, 2026. Research extension of ProveIt web catalog OpenAI family 190.

## Contents
- `paper.tex` — self-contained LaTeX source, with detailed proofs and references.
- `paper.pdf` — compiled paper.
- `check_construction.py` — implicit matrix oracle and checks of the pattern, explicit witness, guard shifts, and adaptive algorithm.
- `checks.txt` — recorded successful run.
- `SOURCES.md` — provenance, upstream dependency map and literature context.
- `Makefile` — reproducible build and test.

## Claims and limitations

The new transfer arguments use the original family 190 pinning and distance propositions as mathematical inputs, not merely the aggregate failure of polynomial removal. They prove an exponential lower bound for arbitrary nonadaptive one-sided testing at arbitrarily large sizes, a branching-plan tradeoff, and an exponential adaptivity gap for a defined promise class (positive inputs are all H-free matrices; negative inputs are the shifted guarded matrices). The adaptive upper bound is not a tester for all far inputs. The work does not establish a two-sided-error lower bound. We did not run the upstream Lean proof or formally verify the new theorems. The Python checks are tests of explicit identities and the algorithm, not exhaustive proofs. A targeted novelty search was done, but priority is not established.

Build: `make` (pdfLaTeX + standard LaTeX packages including TikZ); verify executable checks: `make check` (Python 3, no third-party dependencies).
