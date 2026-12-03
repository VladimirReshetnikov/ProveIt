# Data structure designs

This directory holds delivered research documents whose main contribution is a
**data structure**: a representation together with update and query
algorithms and their worst-case or amortized costs. They come from the same
research deliveries as the theorem packages in
[`docs/theorems/packages/`](../theorems/packages/). They are kept here, apart
from the theorem catalog, and their statements are not listed in
[`docs/theorems/RESULTS.md`](../theorems/RESULTS.md).

Each directory is kept as delivered, except that checksum lists were removed.
It holds the design paper (LaTeX and PDF), usually a reference implementation
and verification script, and the delivery's README and source notes.

Most of the bounds assume imported results from the
[`web/`](../theorems/web/README.md) catalog: the exact rectangular
matrix-multiplication exponent (OpenAI family 379), a thin-product oracle, or
a counting theorem. Each entry below names the input it assumes. The
algorithmic reductions are proved in the papers themselves. ProveIt has not
checked or formalized any of these designs.

## Persistent and dynamic linear algebra

- [`BranchInverse_research/`](BranchInverse_research/paper.tex): **BranchInverse**,
  a real-time fully persistent matrix inverse and determinant.
  - Takes online single-entry updates of a nonsingular n×n matrix over a
    fixed field, starting from any historical version.
  - The update cost is paid for by an incremental checkpoint scheduler on the
    version tree, and a bordered LDU representation survives checkpoint
    changes.
  - Under the balanced rectangular exponent: O(n^((1+√3)/2)+ε) worst-case
    updates, O(n^((1+√3)/2)) inverse-entry queries, O(1) determinant
    queries, and O(n² + m·n^((7−√3)/4)) space.
  - With only the catalogued square and half-thin bounds:
    O(n^(7/5)+ε) updates and O(n^(7/5)) queries.
- [`branchwood_persistent_matrix_inverse/`](branchwood_persistent_matrix_inverse/paper.tex):
  **BranchWood**, a two-scale fully persistent inverse index for the same
  problem.
  - Replay is charged by marking an ancestor halfway along an overlong path.
    Two nested scales of checkpoints store low-rank differences, and rebasing
    is memoized.
  - Under the full rectangular bounds of OpenAI family 379:
    O(n^1.31+ε) amortized updates, O(n^(12991/9920)) worst-case entry
    queries, O(1) determinant queries, and O(n² + U·n^(37/31)) space.
  - With only the square and dual bounds, the exponent is 43/32.
- [`dynamic_pseudoinverse_results_2026-12-02/`](dynamic_pseudoinverse_results_2026-12-02/paper.tex):
  **dynamic pseudoinverses through rank changes**, for positive semidefinite
  matrices under constant-support rank-one updates.
  - Maintains the Moore–Penrose inverse, nullspace projector, rank,
    pseudodeterminant and the trace of the pseudoinverse.
  - When the nullity is O(n^0.503236), updates and entry queries cost
    O(n^1.309914+ε) in the worst case.
  - Assumes the catalogued rectangular multiplication bounds.

## Indexes over matrix products

- [`hot_endpoint_compressed_snapshots_2026-12-03/`](hot_endpoint_compressed_snapshots_2026-12-03/paper.tex):
  **hot-endpoint compressed snapshots**, exact entries of A·diag(w)·B under
  point assignments to all three operands.
  - Assumes the Alman–Vassilevska Williams thin-product entry oracle.
  - For N ≥ D^18: O(N²/D^0.063) preprocessing and space, O(N) amortized
    local updates, O(N²/√D) global updates, and O(D^0.437) worst-case
    queries.
- [`landmark_gram_index/`](landmark_gram_index/paper.tex): a **fully
  persistent landmark Gram index**, exact inner products between any two
  retained versions of a fixed-dimensional integer vector.
  - A generic conversion turns a static thin-product oracle into a branching
    online structure.
  - With the catalogued thin-product theorem AF-F14: O(D^0.437) worst-case
    queries, O(N/D^0.437) amortized updates, and O(N²/D^0.937) space.
- [`quantile_product_research/`](quantile_product_research/quantile_product.tex):
  a **truly subcubic index for weighted quantiles of pairwise matrix sums**,
  i.e. of the n candidate sums A_ik + B_kj for every pair (i,j).
  - Assumes the Alman–Vassilevska Williams selected-entry data structure.
  - Õ(n^(3−7/3000)) preprocessing, then interval-mass and weighted-quantile
    queries in Õ(n^(1−7/3000)) expected time.
- [`weighted_range_quantile_research/`](weighted_range_quantile_research/manuscript.tex):
  **all-pairs orthogonal path queries and bottleneck quantiles**: weighted
  two-edge paths with independent orthogonal restrictions on both edges.
  - Assumes the catalogued rectangular exponent.
  - O(n^(4−2r+r²/4)+ε) preprocessing and Õ(n^r) queries.
  - One query per ordered pair costs O(n^(8−2√7)+ε) in total.

## Persistent satisfiability

- [`psci_dynamic_sat_model_counting_2026-12-03/`](psci_dynamic_sat_model_counting_2026-12-03/paper.tex):
  **persistent separator-contraction indexes** for clause insertions and
  deletions on a fixed tree of overlapping variable bags.
  - Assumes the catalogued subexponential k-CNF counting theorem AF-E01.
  - For fixed clause width and adhesion: deterministic worst-case updates in
    2^o(B)·log(m+1) and constant-time satisfiability queries at any retained
    version.
  - Further compilers maintain counts modulo a fixed prime when the
    interface scopes are linear, and exact integer counts when the union of
    interfaces is small (the latter assuming OpenAI family 107).
