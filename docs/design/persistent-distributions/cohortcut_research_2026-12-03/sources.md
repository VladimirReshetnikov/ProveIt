# Sources and novelty boundary

Reviewed December 3, 2026 (user's local date).

## Pinned repository snapshots

**Durable7** — `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`

https://github.com/VladimirReshetnikov/Durable7/tree/6ca5902dba08d1b8eab5892274f8fcdf875ca73c

Reviewed README; data-structure, derived, and frontier catalogs; proposals for
delta maps, run-delta vectors, contextual ranks, and ancestry structures.
Existing structures already include keyed priorities, monotone-action heaps,
lazy ranges, persistent checkpoints, and structural diffs. The documentation
emphasizes repeated branching from old versions, motivating per-call proofs.

**ProveIt designs** — `90e8198f511d06df13e8215d95d75074c280bbe0`

https://github.com/VladimirReshetnikov/ProveIt/tree/90e8198f511d06df13e8215d95d75074c280bbe0/docs/design

README blob: `28f99c6a4526a74f2fb099c7f0b8f2bd24cbb64f`.
The catalog contains 78 entries across 16 named families plus standalone
designs; some are overlapping write-ups. Occupied directions include affine
merges, distribution comparisons/couplings, finite-state sequence transforms,
catenable sequences, sparse-baseline forests, convex regression, and many
matrix and range-query indexes.

Closest designs:

- MonotonePSQ:
  https://github.com/VladimirReshetnikov/ProveIt/blob/90e8198f511d06df13e8215d95d75074c280bbe0/docs/design/persistent-collections/monotone_psq/paper/monotone_psq_paper.tex
  Existing key-range priority actions and threshold extraction.
- RefreshTree:
  https://github.com/VladimirReshetnikov/ProveIt/blob/90e8198f511d06df13e8215d95d75074c280bbe0/docs/design/persistent-distributions/RefreshTree_research_2026-12-03/paper/refreshtree.tex
  Independent draws with replacement, distinct from CohortCut's fixed-size
  without-replacement set.

No remote repository files were modified. This is an independent research
package, not completed integration into Durable7's nine ports.

## Primary literature

1. **Making Data Structures Persistent.** James R. Driscoll, Neil Sarnak,
   Daniel D. Sleator, Robert E. Tarjan. JCSS 38(1):86–124, 1989.
   https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf
   Persistence background; path copying is not a new claim.

2. **Time Bounds for Selection.** Manuel Blum, Robert W. Floyd, Vaughan Pratt,
   Ronald L. Rivest, Robert E. Tarjan. JCSS 7(4):448–461, 1973.
   https://people.csail.mit.edu/rivest/pubs/BFPRT73.pdf
   https://doi.org/10.1016/S0022-0000(73)80033-9
   Deterministic linear selection for construction and cutoff selection.

3. **An Optimal Algorithm for Selection in a Min-Heap.** Greg N. Frederickson.
   Information and Computation 104(2):197–214, 1993.
   https://doi.org/10.1006/inco.1993.1030
   Classical linear-in-rank heap selection.

4. **Selection from Heaps, Row-Sorted Matrices, and X+Y Using Soft Heaps.**
   Haim Kaplan, László Kozma, Or Zamir, Uri Zwick.
   SOSA 2019, OASIcs 69, 5:1–5:21.
   https://doi.org/10.4230/OASIcs.SOSA.2019.5
   https://drops.dagstuhl.de/storage/01oasics/oasics-vol069-sosa2019/OASIcs.SOSA.2019.5/OASIcs.SOSA.2019.5.pdf
   Section 3.1, Theorem 3 returns the exact set of k smallest binary-heap
   nodes in O(k) total time. CohortCut's stronger construction explicitly
   imports this primitive. Auxiliary amortization remains inside each fresh
   selection invocation.

5. **Dynamic Partial Sorting.** Jiamou Liu, Kostya Ross.
   arXiv:1402.2712v3, 2014.
   https://arxiv.org/abs/1402.2712
   Nearby maintained tournaments for point changes/link/cut and sorted
   smallest-element queries, a different update/output contract.

6. **Generic Techniques for Building Top-k Structures.** Saladi Rahul,
   Yufei Tao. Author manuscript, June 25, 2022; preliminary PODS 2016 version.
   https://www.cse.cuhk.edu.hk/~taoyf/paper/talg22.pdf
   Relevant generic top-k reporting reductions; no universal lower bound or
   superiority claim against them is made.

7. **Weighted Random Sampling with a Reservoir.** Pavlos S. Efraimidis,
   Paul G. Spirakis. IPL 97(5):181–185, 2006.
   https://www.sciencedirect.com/science/article/pii/S002001900500298X
   Author page: https://utopia.duth.gr/~pefraimi/projects/WRS/
   Exponential-priority sampling is established.

8. **Coordinated Weighted Sampling for Estimating Aggregates Over Multiple
   Weight Assignments.** Edith Cohen, Haim Kaplan, Subhabrata Sen.
   PVLDB 2(1):646–657, 2009.
   https://www.vldb.org/pvldb/vol2/vldb09-93.pdf
   https://doi.org/10.14778/1687627.1687701
   Establishes shared-seed ranks and coordinated order samples. The paper's
   one-cohort retention result is a restricted monotonicity consequence,
   not an invention of sample coordination or a solution of unrestricted
   optimal coordination.

## Search coverage

Searches included persistent top-k range updates / bulk priorities; dynamic
weighted reservoir / bottom-k weight updates; coordinated weighted sampling /
permanent random numbers / sample overlap; dynamic sampling without replacement;
heap selection / tournament extreme leaves; and persistent range clamp/range
sort (considered but not selected), alongside the supplied repositories.

No identical full contract and bound was located. A bounded search cannot prove
historical novelty. The defensible contribution is the proposed persistent
interval-action, retained-selection, delta-output synthesis and its analysis.

## Claim-to-evidence map

| Claim | Evidence |
| --- | --- |
| Exactly K exchanges after any valid score batch | Exchange lemma and independent dense-sort tests |
| Branch-safe simpler bound | Per-call path-copy proof and old-parent replay probes |
| Sharper frontier bound | Section 5, cited exact-set heap selection, two independent cutoff specifications |
| Exponential sampling law | Classical sources plus self-contained race proof |
| One-cohort minimum expected replacements | Indicator monotonicity and marginal disagreement lower bound |
| Simultaneous branching optimum | Sum of edge/item lower bounds attained by common clocks |
| Scale-only expected replacement bound | Section 8 and 4,776 exact small-law cases |
| Prototype performance | Structural counters only; no wall-clock speedup claim |
| Numerical exactness | Fraction arithmetic and binary-rational freezing of float inputs |
| Ideal sampling exactness | Mathematical model; default clock generation is approximate |

No third-party implementation or full third-party paper is bundled.
