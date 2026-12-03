# Simultaneous rank universality in multiquadratic fields

Research note, 2 December 2026.

## Contents

- `paper.tex` — complete theorem statements, proofs, dependencies, and comparison.
- `paper.pdf` — compiled 10-page paper.
- `verify.py` — standard-library-only finite checks, including a deterministic explicit root-number instance compiler (`compile_graph(n, edges)`; vertex indices are zero-based).
- `verification.txt` — actual output of `python verify.py`.
- `example_instance.json` — concrete integral Weierstrass models and positive integer generators encoding a four-vertex graph with edges (0,1) and (0,2), under the root-number theorem. It is not certified to have minimal actual twist ranks.
- `SOURCES.md` — source snapshot and dependency ledger.
- `SHA256SUMS` — integrity hashes of the above files.

## Reproduction

Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in this directory. The document uses standard TeX Live packages (including lmodern and xurl). Run `python3 verify.py` to recreate the finite-check output and JSON (Python 3.10+, no dependencies).

## Main results

1. Joint classification: all minimal character-rank functions have independent quadratic parts and at most one common decomposable cubic part; a fixed family of geometrically nonisogenous curves realizes every tuple with given base-rank and dyadic-type vectors in infinitely many disjoint fields.
2. Graph realization: the rank-zero intermediate subfield lattice is exactly the collection of binary subspaces with independent coordinate support. Largest degree is 2^alpha(G); the full census recovers the graph independence polynomial.
3. Complexity: NP-complete optimization decision and #P-complete counting for every fixed positive dimension, in the succinct rank-pattern model. An exponential gap survives identical single-curve histograms and flag laws. The approximation hardness is for the degree itself, not a multiplicative approximation to its logarithm.
4. An unconditional polynomial-time explicit arithmetic reduction for positivity of root numbers at every quadratic subfield of the chosen field. No factorization oracle is needed. This is not a polynomial-time reduction to actual rank-zero on explicit arithmetic input.
5. Fixed-parameter joint quadratic-subfield census by Walsh inversion and quadratic Gauss sums.

## Status and limits

The actual minimal-rank realization and full BSD conclusions take the user-specified recent theorems as hypotheses. The root-number theorem uses classical formulas only. The finite tests check combinatorial identities and local squareclass programming, not global root numbers, analytic ranks, or the recent analytic hypotheses. No Lean proof or verified global novelty claim is included. No repository files were modified.
