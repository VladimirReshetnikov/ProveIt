# Subexponential exact partition functions for low-rank interaction systems

Research derivation, December 1, 2026.

**Main result.** For explicit rational pairwise interaction matrices, reduce the graph by exact elimination and let `s` be the sum of the ceilings of the binary logarithms of the remaining interaction ranks. Let `B` be the sum of the binary logarithms of the domain sizes of vertices whose weighted degree exceeds `ceil(s^0.9)`. The deterministic exact bit time is polynomial in the complete input length L times `2^O(s/sqrt(log(2+s)) + B)`, conditional on the specified upstream clique-contraction theorem. Bounded-degree, bounded-rank systems therefore admit an exponent `O(n/sqrt(log(2+n)))` even when domains are unbounded. A cycle-rank version and a polynomial-space dyadic-residue algorithm are also proved.

## Contents

- `main.pdf`: compiled research paper with complete derivation, assumptions, complexity analysis, examples, limitations, and further research questions.
- `main.tex`: editable LaTeX source.
- `reference.py`: exact finite-reduction reference implementation, using only the Python standard library.
- `test_reference.py`: seeded exhaustive small-instance checks.
- `verification.txt`: recorded output from the checks.
- `sources.md`: upstream statements, inspected files, and provenance.
- `Makefile`: build and test commands.
- `SHA256SUMS`: integrity hashes.

## Reproduction

Run `python3 test_reference.py` in this directory. Run `make pdf` with a standard TeX Live installation (amsmath, amsthm, mathtools, geometry, booktabs, microtype, hyperref, enumitem). Run `sha256sum -c SHA256SUMS` to check original packaged files before rebuilding.

The reference program uses exhaustive finite backends, not the imported fast contraction algorithms. Its tests verify examples of the finite reductions rather than the asymptotic complexity theorem. The theoretical derivation is not a new Lean formalization. No claim is made of independently verifying the upstream theorems, establishing worldwide priority, or demonstrating a practical speedup. See the paper for scope and novelty discussion.
