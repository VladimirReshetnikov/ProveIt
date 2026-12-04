# ForkFlow: Real-Time Persistent Transfer Networks

Research package, 3 December 2026.

ForkFlow maintains exact weighted path sums in a fixed-order DAG under branching single-edge edits. It also supports transient what-if changes, selected transfer blocks, vertex gates, exact sensitivity and Hessian queries, and immutable compiled scenario capsules. A layered DAG represents all interval products of an arbitrary matrix chain (singular factors are allowed).

## Principal bounds

In a fixed-field arithmetic model, assume the rectangular upper bound from the catalogued OpenAI family 379. For `B = ceil(n^(3/4))`, with `n` network vertices and `T` retained edits:

| Operation | Bound |
|---|---|
| Edge addition / assignment | `O_epsilon(n^(4/3+epsilon))` worst-case |
| Path sum, including O(B) temporary edits | `O(n^(3/2))` worst-case |
| All n gate sensitivities to a source-target transfer | `O(n^(7/4))` |
| Full transfer matrix / n-gate Hessian | `O_epsilon(n^(25/12+epsilon))` |
| Re-evaluate compiled h-edge scenario | `O(h^2+1)`, independent of n and T |
| Retained update space | `O(n^2 + T*n^(5/4))` |

The full parameter theorem, alternative batch sizes, unconditional Strassen profile, query scratch, initialization and scope are in `paper.pdf`. The new structural contribution is that sorting buffered forward edits by their tails makes the small interaction matrix unit upper triangular. This eliminates per-edit LDU-factor maintenance and supports query-only edits without creating versions. The midpoint scheduler is adapted from BranchInverse and is credited explicitly.

The main comparison is a restricted-interface, worst-case update-bound improvement over the compact real-time BranchInverse family at a query budget of O(n^(3/2)), and a simultaneous exponent improvement over an eager persistent dense product tree for wide short chains. There is no claim of superiority to every dynamic-inverse data structure or of publication priority. In particular BranchWood has a smaller amortized update exponent. The stronger arithmetic exponents are assumed as requested; the reduction is proved separately. The exact field model is not a bit-complexity bound for huge integers or a deterministic Boolean reachability claim.

## Contents

- `paper.tex`, `paper.pdf`: manuscript, proofs, comparison and references.
- `forkflow.py`: exact finite-field reference implementation. Uses a classical resumable checkpoint generator and ordinary one-sided solves, not the imported fast multiplication kernels. This is a semantics/scheduler prototype, not a production implementation or proof of empirical asymptotic performance.
- `verify.py`, `verification.txt`: reproducible independent checks of arbitrary branching, paused and published checkpoints, transient edits, selected blocks, finite differences, scenario capsules, vertex masks and matrix-chain products.
- `exponents.py`, `exponent_checks.txt`: exact rational tradeoff calculations and grid checks.
- `sources.md`: source and dependency audit including inspected catalog paths and blob SHAs.
- `Makefile`, `SHA256SUMS`: reproducibility and integrity.

## Reproduction

Python 3.10+ and the standard library suffice for the tests. The provided PDF is compiled using pdfLaTeX and standard AMS, Latin Modern, geometry, booktabs, fancyhdr and hyperref packages.

```sh
python3 verify.py
python3 exponents.py
make pdf
sha256sum -c SHA256SUMS
```

The Python implementation has an intentionally simple initialization path, and its generator work-unit counters count reference loop operations rather than machine cycles. It does not implement the fast block query or fast rectangular checkpoint kernels. Tests do not establish the mathematical theorem, which is proved in the paper; nor do they independently verify the assumed catalog theorem. No changes were made to either GitHub repository.
