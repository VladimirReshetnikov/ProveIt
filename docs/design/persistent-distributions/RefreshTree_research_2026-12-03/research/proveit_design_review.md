# ProveIt design survey

Reviewed through GitHub plugin on 2026-12-04 UTC (2026-12-03 client date).
Main branch observed: `0798ded600282085b8aa3df6e00bdca9f4d20da2`.
Catalog file `docs/design/README.md` blob:
`21da2d82f304b25d439a339e3768e3dfb88fe77c`.
Full fetched catalog is in `design_catalog.md`.

## Most relevant existing unconditional collections

| Design | Existing contribution |
|---|---|
| Acted Persistent Finger Tree | O(1) amortized endpoints, O(log min) concatenation plus lazy noninvertible monoid range actions and reversal |
| Content-Defined Fingerprint Rope | Persistent string with history-independent fingerprints, expected logarithmic LCP and shift-invariant diff |
| Persistent Klee–Gap Interval Tree | Logarithmic interval updates, stabbing, windowed measure, peak overlap, longest gap, first-fit |
| Elastic interval map | Edited coordinate line, O(log n) open/close gap regardless of straddling intervals |
| MonotonePSQ | Priority search queue with order-preserving noninvertible range actions; output-sensitive batch eviction |
| ScaleSampleTree | Key-ordered weighted sampling with multiplicative range actions, exact grouped batch sampling |
| Fenchel tree | Piecewise linear-quadratic convex functions, constant-time conjugation/Moreau/quadratic actions, logarithmic evaluation |
| Sparse tree inference | Exact tree inference in O(log(k+2)) where k is current changed-factor support |
| PatchForest | Fully persistent sparse tree inference in O(log²(k+2)) |
| Dynamic Hamming shells | Exact dynamic radial profiles on full Boolean cube in soft-O(N^0.4458), including dense radial updates; q-ary extension already included |

The catalog also contains 10 persistent/dynamic linear algebra indexes; 7 persistent cross-version Gram/correlation indexes; 8 range-join/order/distinct/mode indexes; product-coefficient indexes; subgraph counting; substring Hamming, affine matching, common substring windows; path indexes; and cactus/tree transport sensitivity. Most of these use the repository's imported new matrix-multiplication claims. See the full catalog for costs and paths.

## Six newest unindexed ZIPs

Their text sources were extracted to `design_sources/` using the GitHub `fetch_file` base64 interface. They were not modified, and source repositories were not modified.

1. `docs/design/AffineMerge_research_2026-12-03.zip`, blob `4860422e42f4b337b63d1069412031457a5b94a5`.
   - An array region is affine in an immutable anchor, except at finitely many anchor VALUES (which can occur at scattered coordinates).
   - Semantic 3-way merge creates at most one new exceptional value per region, and conflict mask at most three.
   - O((P+E) log(n+1)) time, O(P+E) fresh space; E counts exception multiplicity across common regions.
   - Logarithmic range affine and fixed-coordinate copying; exact conflict count/rank/select.
   - Explicit open questions: range aggregates, reanchoring, shared dictionary refinement, polynomial/ordered-guard function families.

2. `docs/design/RatioBridge_2026-12-03.zip`, blob `a0e78b5b9d47b3dc1c9d112dec82594b3cdac872`.
   - Persistent nonnegative coordinate weights with point assignments and multiplicative range actions.
   - For two roots reached by k combined edits from common ancestor, extract O(min(n,2k+1)) proportional runs in O(1+k log(1+n/k)).
   - Exact total variation/overlap/triangular discrimination, maximal coupled samples, optimal refresh of one old sample, threshold likelihood statistics and residual sampling.
   - Optional sorted spectrum O(r log r) build, O(log r) all-threshold Bayes/hockey-stick queries.
   - Explicit open questions: insert/delete alignment, exact packed implementation, output-sensitive batch refresh of indexed samples.

3. `docs/design/patchorbit_research_2026-12-03.zip`, blob `b1e4464d9d97778a6356e8ade3b1fa296fed6f60`.
   - Sparse online rewiring of fixed function graph; k currently changed successors.
   - O(n log n) baseline preprocessing; O(log(k+2)) worst-case successor assignment/restoration, long jump, first-hit, tail/cycle query; O(k+1) logical current storage.
   - Weighted functional kernel has at most 8k vertices and constant local structural recourse per endpoint change.
   - Published worst-case top-tree backend is a theoretical interface; implemented backend is amortized splay link-cut.
   - Fully persistent O(log² k) logical-memory simulation proved, not implemented.

4. `docs/design/mobius_rope_research_2026-12-03.zip`, blob `f26ad60c4195dbd889125f19cc00ea46893ef6af`.
   - Exact projective-line matching via recency cache of three distinct points and cross-ratios.
   - Concatenation changes exactly r(A)+r(B)-r(AB) <= 3 tokens.
   - Persistent O(log H) editing reduction, O(1) whole comparisons using published optimal dynamic strings backend; actual rope prototype scans LCP.
   - Implemented frozen index has O(n log n) build, O(n) space, O(1) projective LCE.
   - Already proves sharply t-transitive group compiler; higher-dimensional projectivities excluded because degenerate tuples defeat sharp transitivity.

5. `docs/design/minorant_tree.zip`, blob `37490155f4f5c8f7165adc274d9c6ea48c9c897e`.
   - Fully persistent exact weighted L2 isotonic regression via translation-invariant hull edge trees.
   - O(n) build; O(log² n) updates/insert/delete/split/concat/subrange fit/range affine; O(log n) point fit; O(1) SSE/block count/global affine.
   - Open: O(log n) updates; generalizing to tree/series-parallel partial orders.

6. `docs/design/taut_tree.zip`, blob `c6cc57a2117ecb281a67fb65ef2cad5a4f853b53`.
   - Fully persistent exact weighted 1D TV/fused-lasso through relative-vector visibility hourglasses.
   - O(log² n) theoretical edits/split/concat/subrange denoising; simplified prototype log³ n.
   - O(log n) fitted point; O(1) objective/TV/segment count; O(m) materialized segments.
   - Open: higher-order trend filtering; dynamic-tree fused lasso.

## Candidate gaps worth evaluating

- **Indexed batch sample refresh**: RatioBridge only refreshes one certified sample. For an iid pool indexed by coordinate, run-constant acceptance probabilities plus binomial subset selection could skip accepted samples and report actual changed labels in output-sensitive time. Expected changed count m*TV is optimal for sum of coordinate changes. Need verify conditional iid law and prior art in dynamic sampling; ScaleSampleTree already supplies batch splits, so novelty must be in maintenance/refresh rather than sampling alone.
- **Ordered optimal transport of related distributions**: RatioBridge does not compute Wasserstein-1. CDF difference is monotone within each proportional run, so at most one zero-crossing per run. An augmented persistent weighted tree could compute exact W1 with O(r log n) work after pair extraction, versus full support traversal. This is likely a useful corollary rather than a major standalone breakthrough unless richer order-edit or transport-plan operations are included.
- **Range-add sampling/comparison** is explicitly outside RatioBridge: likelihood ratios need not stay constant. Anchor-value geometric indexes might compress affine weight relations, but normalization and arbitrary queried likelihood thresholds make aggregate formulas nontrivial. Avoid claiming an O(k) run representation for additive updates.
- **AffineMerge range aggregates/ordered guards**: would need a value-position occurrence index that can handle repeatedly shared exception maps without enumerating them; possible bridge to persistent wavelet structures.

No worldwide novelty claim is justified solely by absence from this repository.
