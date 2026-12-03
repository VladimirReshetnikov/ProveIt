# The exponential amortization law for graph tensor libraries

Research note, December 3, 2026. Start with **paper.pdf** (10 pages).

## Main theorem

Assuming the quadratic spectral mass inequality used in the ProveIt collection, consider a library of `N` distinct `k`-edge matchings, or `k`-edge trees on subsets of `n` labeled vertices. Each branch is a graph tensor of individual ordinary and asymptotic rank `q^k`. Fully tagged direct sums of rooted forests are also covered (different root choices are different tags, even for identical edge supports).

For every admissible library size, the minimum possible joint asymptotic rank lies between

```
max(q^k, N*((q+1)/2)^k)
```

and an explicitly bounded polynomial factor times this expression. A uniformly random library without replacement satisfies the upper bound with probability at least `1-2^(-s)` with the constants in Theorem 1.1. The same event guarantees the bound over all fields, conditional on the all-field mass inequality.

For fixed `q` and `k >> log(n)`, the optimal exponential amortization factor has logarithm per edge equal to `min(log(N)/k, log(2*q/(q+1))) + o(1)`. In particular, at `q=2` the sharp threshold is `N=(4/3)^k`. The full spanning-tree and rooted-forest libraries have stronger bounds: for even `n`, the balanced-cut certificate approximates their joint asymptotic rank within `e/2`, uniformly in `q` and the forest edge count (spanning trees have `k=n-1`). The full perfect-matching library has explicit finite lower and upper bounds, and an asymptotically exact rank formula if `q/m -> infinity` on `2m` parties.

For any library of equal-edge-count bipartite graphs, exact additivity occurs if and only if the union is bipartite. The theorem also gives an explicit odd-cycle defect bound and exact rank of certain one-factorization libraries.

## Contents and reproduction

- `paper.tex`, `paper.pdf`: complete mathematical statements and proofs.
- `verify.py`: dependency-free finite arithmetic and combinatorial regression checks.
- `verification.txt`, `verification.json`: actual run output and exact finite witness data.
- `SOURCES.md`: source paths, inspected blob hashes, and novelty boundaries.
- `PROOF_AUDIT.md`: proof-critical assumptions, checks, and limitations.
- `Makefile`, `SHA256SUMS`: rebuild and integrity checks.

Run `sha256sum -c SHA256SUMS` before rebuilding, then `make verify` and `make pdf`. Requires Python 3.8+ and a standard pdfLaTeX installation with AMS, Latin Modern, microtype, booktabs, enumitem, xcolor, hyperref, fancyhdr and geometry packages.

## Status

A human-readable proof conditional on the catalogued all-field mass inequality and classical spectral duality. No independent certification of the imported inequality, Lean formalization, worldwide priority claim, or uniform finite-power decomposition is supplied. The random existence theorem does not assert an efficient deterministic construction or ordinary arithmetic circuit savings. The finite tests do not compute unknown spectral points. No repository files were modified.
