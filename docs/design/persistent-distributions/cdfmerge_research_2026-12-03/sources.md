# Sources and scope of the research claim

Review date: December 3, 2026 (America/Los_Angeles).

## Proposed contribution

CDFMerge constructs a new ordinary persistent distribution whose CDF is a weighted quantile or ordered weighted average of input CDFs. For a fixed number of versions obtained by k point/range-multiplication edits from a common ancestor, the construction uses O(1 + k log(1+n/k)) exact arithmetic operations and fresh records. It also returns the optimal weighted pinball/Wasserstein-median objective in the same bound for quantile mode.

The proposed contribution is the shared-profile construction, the stable complete-order certificate, exact atom corrections when selectors change, the bound on order changes, and ordinary-output closure. Neither the aggregation statistic, the transport identity, nor persistence itself is new. The research includes a scoped prior-art search, not a proof of worldwide priority or a claim of universal optimality.

## Repository review

- [Durable7](https://github.com/VladimirReshetnikov/Durable7): initial reviewed tree `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`. Important documents: `docs/reference/data-structure-catalog.md`, `docs/proposals/persistent-monotone-action-heap-2026-07-29.md`, `docs/proposals/persistent-run-delta-vector-2026-07-29.md`, and `docs/proposals/contextual-rank-sequence-2026-07-25.md`. These establish the breadth of existing persistent and range-action structures. CDFMerge is a research prototype, not a new Durable7 port or a claim to have passed its release gates.
- [ProveIt design inventory](https://github.com/VladimirReshetnikov/ProveIt/blob/66fe37293e7e88c4d796ef02a70e00e779012e0d/docs/design/README.md): primary pinned comparison commit `66fe37293e7e88c4d796ef02a70e00e779012e0d`; README blob `184b2122d1429522cf1a598d6f776be763b2c2aa`.
- [RatioBridge](https://github.com/VladimirReshetnikov/ProveIt/blob/66fe37293e7e88c4d796ef02a70e00e779012e0d/docs/design/persistent-distributions/RatioBridge_2026-12-03/paper/ratio_bridge.tex), paper blob `3d78b1aab63aead915bbd91ef1d3a4f15b7c57cf`: earlier scalar/core proportionality certificates, pair synchronization, edit-boundary entropy bound and separable distribution statistics.
- [PrefixTransport](https://github.com/VladimirReshetnikov/ProveIt/blob/66fe37293e7e88c4d796ef02a70e00e779012e0d/docs/design/persistent-distributions/prefix_transport_research_2026-12-03/paper.tex), blob `2b4abd96ae96f1476cfea4929c6960ddaa2030d5`: exact pairwise cumulative geometry, polynomial CDF functionals and transport duals. This paper was added during the investigation; the initial proposed scalar-transport direction was abandoned because it overlapped. CDFMerge instead creates a new multi-input distribution and repairs switch atoms.
- Final inventory check: ProveIt head `d1ad3bacd9856460532779a68486ddc2faeee3ad` (commit time 2026-12-04 03:08:10 UTC, December 3 locally). The design README retained blob `184b2122d1429522cf1a598d6f776be763b2c2aa` and contained no CDFMerge or CDF-median construction entry. The four distribution entries were ScaleSampleTree, RatioBridge, PrefixTransport and RefreshTree.

No files were written to either repository. Existing implementations are linked for attribution, not copied into the package.

## Primary literature

1. **Carlier, Chenchene, Eichinger.** *Wasserstein Medians: Robustness, PDE Characterization, and Numerics.* SIAM Journal on Mathematical Analysis 56(5), 6483–6520, 2024. [DOI](https://doi.org/10.1137/23M1624786), [revised author text](https://arxiv.org/html/2307.01765v2). Section 4 establishes vertical CDF median selections; Section 7 discusses sorting. This supplies the statistical and variational object; no claim is made to invent it.
2. **Hora, Fransen, Hawkins, Susel.** *Median Aggregation of Distribution Functions.* Decision Analysis 10(4), 279–291, 2013. [DOI and publisher](https://doi.org/10.1287/deca.2013.0282). Direct prior work on median cumulative probabilities for expert distributions.
3. **Yager.** *On ordered weighted averaging aggregation operators in multicriteria decisionmaking.* IEEE Transactions on Systems, Man, and Cybernetics 18(1), 183–190, 1988. [DOI](https://doi.org/10.1109/21.87068). The rank-weighted scalar aggregation operator is classical; this package specifies ascending-rank weights.
4. **Driscoll, Sarnak, Sleator, Tarjan.** *Making Data Structures Persistent.* Journal of Computer and System Sciences 38(1), 86–124, 1989. [DOI](https://doi.org/10.1016/0022-0000(89)90034-2), [author PDF](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf). Foundational persistence and path-copying context.
5. **Carlier–Chenchene–Eichinger authors' code.** [structures.py](https://github.com/TraDE-OPT/wasserstein-medians/blob/main/structures.py), inspected blob `af3ffa73b65689dc72b5520438b0646eaaa42728`. `from_sample_to_cdf`, `make_median_cdf` and `from_cdf_to_sample` give a concrete dense CDF construction comparator. Its GPL implementation is not copied or redistributed here. The fixed-input-count dense output work is linear in support size.

## Comparisons deliberately not claimed

- No new Wasserstein-median statistic or OWA definition.
- No uniform sublinear guarantee for independently built or unrelated inputs.
- No theorem in terms of only the number of final unequal coordinates.
- No claim that a median-of-medians equals a median over the original voters.
- No arbitrary-coordinate edits, higher-dimensional transport, or W2 barycenters.
- No constant-time arbitrary-precision arithmetic or machine-checked formalization.
- No wall-clock speedup against optimized NumPy or other numerical packages. Delivered experiments count tree visits, fresh cores, and dense output cells.
- No universal lower bound excluding every deferred aggregation representation. A single-level symbolic aggregate can be constructed cheaply; CDFMerge instead returns an ordinary tree without merge-expression depth in subsequent base operations.
