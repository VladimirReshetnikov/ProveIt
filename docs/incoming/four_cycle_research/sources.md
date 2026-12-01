# Sources and dependency audit — 2026-12-01

## Imported premise

Accessed through the GitHub connector, using the default branch (`main`). Blob SHA identifiers pin the fetched text, not necessarily entire repository commits.

| Source | Blob SHA | Role |
|---|---|---|
| [openai/math, lean/docs/107.md](https://github.com/openai/math/blob/main/lean/docs/107.md) | `0007f291d081b9c9011cef37a0585778a44e2952` | Scope of formalization, exact square and rectangular formulas |
| [openai/math, lean/docs/379.md](https://github.com/openai/math/blob/main/lean/docs/379.md) | `b1a856319056d10c922672e8dda0bb924355aaa4` | Independent description within the same collection of the same formula and model |
| [openai/math, lean/ComparatorChallenges/MatrixExponent.lean](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MatrixExponent.lean#L92-L131) | `3dad39587df3a08b3904bf258eae27b863553e4b` | Exact formal program correctness, rounded dimensions, infimum definition and formula; this is a comparator statement file, not the solution proof |
| [openai/math, CONTENTS.md](https://github.com/openai/math/blob/main/CONTENTS.md) | `7d4a8770643439016a70f23a4524d0ebacc78900` | Survey of available algorithmic inputs |

The only nonclassical premise used in the new proof is the upper bound from the rectangular exponent formula. It is accepted as correct per the research request. The repository's documentation and comparator statements were examined, not an independent Lean build or complete verification of the underlying research paper. The exact algorithmic derivation uses a fixed base bilinear scheme, not a claim of uniformity from the comparator alone.

## Other requested repositories examined

- [anthropics/formal-math README](https://github.com/anthropics/formal-math/blob/main/README.md), blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`; and [ETH project README](https://github.com/anthropics/formal-math/blob/main/eth/README.md), blob `0b3dcf4a858ff802b3275fc5999ffb134c74de60`. Surveyed alternative sources; no theorem from them is necessary for the result.
- [AxiomMath/erh-totally-real README](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md), blob `45d32957cf2ea12564176713cbfa745dd514d4a5`. Surveyed but no analytic-number-theory premise used.
- [VladimirReshetnikov/ProveIt/docs/incoming](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/incoming): directory names surveyed, and selected related README files fetched: `weighted_range_quantile_research` (`b5ca9e2bb349d459aa732632892af0cf6c16d27e`), `sparse_lowrank_exact_research` (`48f9b572f5bc7296bf5ff58c1852ac1ab9e08991`), `submodular_flow_research` (`ef9e995d5740282d24e3e7318bc2f807ca0a7787`), `cubic_matching_research` (`a43a85437cbab34839bcaa6d79fa3d698ce82c7d`), `ai_math_research` (`b2ceeaea6334c5f365d20cbd301f5a9d8004f823`). These were examined for overlap, not used as premises. The full directory and all papers were not read. No changes made to any repository.

## Related public literature (targeted search)

- R. Yuster and U. Zwick, [Detecting short directed cycles using rectangular matrix multiplication and dynamic programming](https://math.haifa.ac.il/raphy/papers/cyc.pdf), SODA 2004. Classical degree-class path-contraction algorithm. Its ideas are prior art, not asserted new.
- [Subgraph Counting in Subquadratic Time for Bounded Degeneracy Graphs](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/html/LIPIcs.ICALP.2025.124/LIPIcs.ICALP.2025.124.html), ICALP 2025, Section 6. States the square-exponent bound for cycle counting and its colored weighted formulation. For k=4 this is (4 omega - 1)/(2 omega + 1).
- B. Dudek and P. Gawrychowski, [Counting 4-Patterns in Permutations Is Equivalent to Counting 4-Cycles in Graphs](https://doi.org/10.4230/LIPIcs.ISAAC.2020.23), ISAAC 2020, [abstract](https://arxiv.org/abs/2010.00348). Provides near-linear-overhead bidirectional reductions and states the previous 1.48 exponent. The manuscript uses their published reduction for the permutation corollary.
- W. Baur and V. Strassen, [The complexity of partial derivatives](https://doi.org/10.1016/0304-3975(83)90110-X), TCS 22 (1983), 317–330. Classical derivative principle; we give an explicit reverse-mode proof.
- P. Burkhardt and D. G. Harris, [Simple and efficient four-cycle counting on sparse graphs](https://arxiv.org/abs/2303.06090), 2023. Prior exact per-edge and per-vertex counting, O(m average-degeneracy) time, at most O(m^1.5) worst case.
- M. Opler, [Inapproximability of Counting Permutation Patterns](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.145/LIPIcs.ICALP.2026.145.html), ICALP 2026. Related discussion of hard four-patterns and recent work; not a premise.
- [izulin/rectmatmul](https://github.com/izulin/rectmatmul): related independent rectangular exponent upper bounds and applications. Not needed as a premise and not fully audited here.

The comparison is against the documented square-exponent formula, including its substitution at 9/4. It is not a proof of priority, a claim about the fastest possible algorithm, or a comprehensive literature survey. The claimed novelty is the candidate combined explicit exponent derivation, all-edge weighted sensitivity and marked-set profile extension, and bit-model transfer.
