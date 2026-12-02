# Superlinear lower bounds for circuits with bounded-ambiguity existential gates

Research note, 1 December 2026. The mathematical results assume the catalogued exact-counting theorem AF-E01; OpenAI's fixed-width result is additionally used for the polynomial-space statements. No independent verification of those inputs, formal proof, or priority claim is made.

## Contents

- `paper.tex`, `paper.pdf`: complete 10-page manuscript and compiled PDF.
- `verify.py`: dependency-free Python reference implementation of the signed CNF compilation and reachable-input ambiguity tests, with a small-instance DPLL counter.
- `verification.json`: results of the reproducible finite checks.
- `SOURCES.md`: provenance and related-work comparison.
- `Makefile`: rebuild and run checks.

## Results

1. An existential gate specified by a width-k CNF with at most B witnesses of a bits on reachable inputs compiles to a signed count with O(B(a+1)) private variables. The validity of the advertised ambiguity can also be tested by signed counts.
2. One language in E^NP has infinitely many lengths N on which every admissible circuit satisfies max(3,k+1)^2 (N+Q) > c N sqrt(log N)/log log N, with Q = g + sum_i B_i(a_i+1). The paper uses a harmless regularization for small N.
3. Exact projected model counting and exact uniform sampling of distinct outputs take subexponential time for fixed width, bounded ambiguity and a linear number of hidden bits.

## Reproduce

Run `make verify` and `make paper.pdf`. Python 3.10+ and a standard LaTeX installation suffice. The Python checks are finite tests of the new reductions, not a demonstration of the imported asymptotic counting algorithm. The proofs in the paper supply the asymptotic argument.
