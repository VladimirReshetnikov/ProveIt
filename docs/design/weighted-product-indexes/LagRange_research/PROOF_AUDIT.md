# Proof and implementation audit

| Obligation | Treatment |
|---|---|
| Exact frozen count | Reduce each stored interval and threshold to one thin integer matrix product entry. Input AF is assumed. |
| All-lag bridge | Reverse one operand and multiply packed nonnegative coefficient vectors, choosing a radix that prevents carries. Prefix accumulation reconstructs cumulative counts. Classical near-linear multiplication supplies the soft-O cost. |
| Both orientations | Store incoming/outgoing counts for each source mask separately; the latest rebased endpoint supplies a base pair after either endpoint changes. |
| Sparse signed corrections | Expand with one current and one base operand; prefix queries and residual lists account for repeated assignments, cancellations, and self-pairs. |
| Global freeze | Seal after K rebases, preserving residuals. The live dirty list/bridge frontier has at most K entries (up to the transient insertion); allocate new and old frozen indexes within constant factors. Reset per-epoch stamps, so unbounded streams do not require unbounded counters. |
| Amortization | Each rebase is paid for by h edits of that row; each freeze by K rebases. Charge construction time, prefix arrays, bridge writes, and the initial preprocessing separately. |
| Pair selection and report | Nonnegative masses make cumulative ranks monotone; descend stopped source tree, then scan the selected leaf or report populated leaves with rank/successor queries. The alternative full scan caps reporting time. |
| Aggregate labels | Interval-tree vectors over labels, O(log N) updates per assignment and polylogarithmic query overhead. Overlapping intervals follow ordered Cartesian semantics. |
| Word sizes | Polynomial input values, sums, products and address bounds fit a constant number of sufficiently large RAM words. Packed convolution is costed by bit length, not as a unit-cost large integer. |
| Literature comparison | Explicit-table comparisons at matched stated budgets; published STACS 2024 general upper-bound specialization, not a lower bound. |

Two reference backends test correctness independently of AF. Python large-integer multiplication is not a time-complexity demonstration. Recorded tests compare against direct enumeration, including repeated rebases/freezes and self-queries. `verify_masks.py` adds masked base/current queries, reporting, and selection. Aggregate pair operations are mathematical extensions rather than separately implemented tests.

Remaining limitations: restricted short universe; amortized point-update bound; no persistence or concurrent update protocol; no actual compressed-oracle implementation, practical speed benchmark, machine-checked proof, independent referee, exhaustive novelty audit, or general optimality claim. The source files and reference tests are included so these limitations can be addressed in follow-up work.
