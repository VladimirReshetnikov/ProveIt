# Prior art, contribution, and scope

## What this artifact contributes

ClampIndex is a **proposed synthesis** of persistent positional trees, counted
value histograms, balanced-tree split/join, and composed nondecreasing actions.
The contribution is their combination: whole-array nonlinear transformations
and arbitrary point replacements coexist with exact positional statistics,
with worst-case operation bounds that remain valid when updates branch from
any retained version.

The numerical action is `x -> min(hi, max(lo, a*x+b))`, with `a >= 0`.
Infinite endpoints, zero slope, and constant resets are included. The key
maintenance rule repairs each ancestor histogram by removing the point's old
value and inserting its new value. It does not reconstruct that histogram by
merging the two children. This supports logarithmic global actions and
quadratic-logarithmic point replacement without amortizing work over a linear
version history.

This is **not an exhaustive priority result or an optimality theorem**. The
review did not identify a source giving this exact complete contract. That
limited search result does not establish that no equivalent construction has
previously appeared. Existing components are credited below.

## Established ingredients and closest comparisons

| Source | Established ingredient or comparison | Boundary of this artifact's claim |
| --- | --- | --- |
| Ji's segment tree beats; Lau–Ritossa [1–2] | Extrema-based recursive clipping; amortized bounds for positional range updates and sums | ClampIndex gives a different worst-case tradeoff for **global** actions plus point replacement. |
| PAM; Sun–Blelloch [3–4] | Functional augmented maps and nested maps for geometric range queries | Nested positional/value summaries are established; they are not claimed as an invention here. |
| Blelloch–Ferizovic–Sun [5] | Join-based algorithms across AVL and other balanced trees | Histogram balancing, split, and join use existing techniques. |
| Driscoll–Sarnak–Sleator–Tarjan [6] | Systematic persistence and preservation of historical versions | Structural sharing and path copying are established. |
| Durable7 and MonotonePSQ [7–8] | Persistent collections, lazy monotone priority actions, and the clipped-affine action family | MonotonePSQ's priority minima and threshold eviction do not supply ClampIndex's positional sums, moments, or quantiles. |

A value-ordered multiset can already cap a whole tail efficiently by splitting
at the threshold and coalescing its multiplicity. A minimum summary can also
be transformed directly under a monotone function. The extra difficulty here
is retaining positional statistics while subsequent point replacements can
separate values that earlier noninvertible actions made equal.

## What the asymptotic separation establishes

The paper compares ClampIndex with a specified standard segment tree beats
algorithm and its direct path-copying adaptation. For a power-of-two length
`n = 2m`, the retained parent is `[-1, q+1, -2, q+2, ..., -m, q+m]`.
Capping it at any integer from `1` through `q` requires linear traversal:
every aligned block of at least four entries has both its largest and
second-largest distinct values above the cap and its minimum below it.
Branching each cap from the same parent repeats that work. Different
thresholds also avoid reuse through exact-operation memoization.

This is an algorithm-specific separation, not a lower bound for every
persistent clipping structure. Beats supports general positional range
updates and uses less initial storage; its amortized guarantees remain useful
for the workloads to which they apply.

## Exact interface restrictions

- **Actions apply to the entire array.** The stated bounds do not cover
  arbitrary positional subrange caps, floors, or affine actions. Such an
  update may change many values in every ancestor histogram, so the single
  old/new-value repair argument does not apply.
- Positions and array length are fixed. Point replacement is supported;
  insertion, deletion, concatenation, and arbitrary version merging are not
  included in the contract.
- The bounds count exact scalar operations and allocated persistent nodes.
  Growing integer/rational bit lengths and eager reclamation of discarded
  histories require separate accounting. The implementation accepts exact
  integers and rational numbers, not floating-point approximations.
- The reference is standalone. Compatibility with Durable7 means a possible
  future immutable, fixed-index-array API with explicit snapshot and numeric
  policies. This delivery does not modify either source repository or claim
  nine-language integration.

## Reviewed primary references

1. Ruyi Ji. *A simple introduction to “Segment tree beats”*, the author's
   English account of his 2016 Chinese national-team report.
   [Author's post](https://codeforces.com/blog/entry/57319).
2. Joshua Lau and Angus Ritossa. *Algorithms and Hardness for Multidimensional
   Range Updates and Queries*, ITCS 2021, article 35.
   [Paper](https://doi.org/10.4230/LIPIcs.ITCS.2021.35).
   Printed page 35:3 states the relevant amortized bound; reference 18 identifies Ji's report.
3. Yihan Sun, Daniel Ferizovic, and Guy E. Blelloch. *PAM: Parallel Augmented
   Maps*, PPoPP 2018. [Paper](https://arxiv.org/abs/1612.05665).
4. Yihan Sun and Guy E. Blelloch. *Parallel Range, Segment and Rectangle
   Queries with Augmented Maps*, ALENEX 2019.
   [Paper](https://arxiv.org/abs/1803.08621).
5. Guy E. Blelloch, Daniel Ferizovic, and Yihan Sun. *Just Join for Parallel
   Ordered Sets*, SPAA 2016; arXiv title *Parallel Ordered Sets Using Join*.
   [Paper](https://arxiv.org/abs/1602.02120).
6. James R. Driscoll, Neil Sarnak, Daniel D. Sleator, and Robert E. Tarjan.
   *Making Data Structures Persistent*, JCSS 38(1), 1989.
   [Author-hosted paper](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf).
7. [Durable7 README](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/README.md).
8. [MonotonePSQ paper](https://github.com/VladimirReshetnikov/ProveIt/blob/f2e8cb47ab7b0b0af1fd8c0c40c22bbb74f3b635/docs/design/persistent-collections/monotone_psq/paper/monotone_psq_paper.tex)
   and the [ProveIt design catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/f2e8cb47ab7b0b0af1fd8c0c40c22bbb74f3b635/docs/design/README.md).

## Repository snapshot metadata

The reviewed Durable7 snapshot is commit
`6ca5902dba08d1b8eab5892274f8fcdf875ca73c`; its README blob is
`a8e25464f331843ffff78c4a2b03df86ef592d43`.
The recorded ProveIt snapshot is
`f2e8cb47ab7b0b0af1fd8c0c40c22bbb74f3b635`.
The initial design-catalog blob
`02afdd22b2b1ce6e70eab0427bafba0fcc719ad3` was subsequently verified at that
exact commit. MonotonePSQ's paper blob there is
`a3b7c04f2fa6d3e7b4694b66fe0f9e83727f999b`.
Machine-readable URLs, identifiers, and review limits are in `sources.json`.
