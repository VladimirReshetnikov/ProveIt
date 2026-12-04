# Claim and evidence map

| Claim | Paper proof | Inputs / status | Executable evidence |
| --- | --- | --- | --- |
| Full persistence with current-live-state dictionary cost | Lemma 2.2, live-record persistence compiler | Classical immutable AVL; all payload initialization counted; +1 handle cost; addresses opaque | `persistent_memory.py`, six independent tests |
| O(S(d)+C(d)log k+log² k) arbitrary-tree edit/query | Theorem 3.1 and Sections 3.2–3.6 | Inherited sparse-tree reduction; classical worst-case top-tree interface; proved composition | Compiler and virtual-tree algebra tested separately; complete top-tree adapter not shipped |
| O(d²log k+log² k) fresh retained cells | Theorem 3.1; separate immutable payload accounting | Exact current dictionary deletion; no matrix copy per AVL copy | Matrix identity-sharing and support-vs-history tests |
| O(1) fork and partition | Handle/root sharing and cached scalar | Immutable version handle | Compiler and path tests |
| O(log k) path edits/folds/resets | Theorem 4.2; associative gap summaries | O(1)-cost baseline oracle and monoid units; baseline equality for canonical support | Complete `patchfold.py`, 311,292 exact matrix equalities |
| Logarithmic interval transplant across versions | Theorem 4.2; constant number of AVL split/join operations | Same baseline object; same absolute interval; both input support sizes | Independent materialized arrays; different-position patch copy experiment |
| Improvement over O(log n) full-tree comparator | Section 1 regime calculation | k=polylog(n), or log²(k+2)=o(log(n+2)) for general tree | Asymptotic deduction; finite experiments only illustrate structural behavior |
| Optional d^(9/4+epsilon) algebraic cost | Dimension-exponent corollary | Accepted web-catalog 379.6 arithmetic exponent and standard fast linear-algebra reductions | Not benchmarked or implemented by prototype |
| Singular / zero factor correctness | Contraction identity; Appendix A; no-division path monoid | Exact fields; semiring variant separately stated | Rank-one/zero matrix path cases; 560 zero-partition tree states |

## Boundaries

The paper does not claim global optimality, exhaustive worldwide novelty,
or speedups for dense-change workloads. The general tree is fixed, and all
versions refer to one baseline. Address words cover all allocations, even
temporary query branches. Rational bit growth, real numerical conditioning,
baseline rebuilding, arbitrary tree scenario merges, and immediate
reclamation of large histories are not hidden in the online bounds.

The static sparse-tree method is credited to the existing repository
paper. Generic persistence, augmented ordered trees and split/join are
classical. The new result is the fully specified shared sparse-inference
construction and proof with support-sensitive deterministic worst-case
accounting; PatchFold is its directly implemented companion specialization.
