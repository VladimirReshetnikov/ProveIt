# Provenance and scope audit

Access date: December 2, 2026. GitHub connector reads, main branch unless noted. No GitHub writes.

## Exact dependencies

1. [ProveIt theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `0ef41b14351c2ae0b3bdfb96d35c5c0043926dd2`. At inspection it listed 229 research packages and 91 theoretical computer science packages. Its statements are explicitly not an independent proof audit.
2. [Web catalog README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `985b403abcdc6749a166aefe6a974b19fb85d911`. The `web` subdirectory was inspected, including the OpenAI and Anthropic theoretical computer science material. The OpenAI snapshot is pinned to commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
3. [OpenAI family 379, Lean scope](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md), blob `c2802f8ff071abfd34153f02e615880af1e6e360`. This is the direct source of the imported exact rectangular identity, with links to statement and implementation.
4. [ComparatorChallenges/MatrixExponent.lean, lines 1–131](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean), blob `3dad39587df3a08b3904bf258eae27b863553e4b`. The `rectangular_exponent` statement is at lines 121–131; `formalOmega` is the infimum over exponents with arbitrary positive slack; the gate definition charges add, sub, mul; correctness is formal polynomial equality. The comparator uses `sorry` as a challenge interface. Its linked implementation is [ExactExponent.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean). The exact statement is taken as an assumption as instructed, and the implementation and all transitive imports were not audited or built in this work. The square-only printed theorem does not itself justify the full rectangular identity.
5. [ProveIt block tensor paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/proveit_complexity_dec02/paper.tex), blob `074435ab6c2c5243efd83c3f3da0f28c3ea07343`. In particular, sections “Exact exponent for cycles and rectangular matrix chains”, “Multi-theta blocks and the exact anisotropic transition”, and further research question 1. It proves the constant-width case and specifically leaves varying widths open. The cycle lemma is re-proved here; the articulation argument is included for completeness. This is the direct starting point for the new deductions.

## Targeted catalog screen

The main index and OpenAI theoretical-computer-science family index were inspected; README and/or relevant statements from the following packages were read while choosing a target:

- `asymptotic_sum_formula`: exact matrix multiplication spectral sum formula, not the varying-width theta network result.
- `proveit_complexity_dec02`: direct predecessor, explicitly states the open question addressed here.
- `low_rank_product_research`, `sparse_chain_complexity`: final-rank and output-sparse matrix chains, different promises.
- `subset_transform_complexity_2026-12-01`, `weighted_counting_transfer`, `determinant_partition_research`, `degree_constrained_forests`: unrelated counting/transform transfers screened to avoid duplicating existing research directions.
- `scalar_matrix_complexity_2026-12-01`: scalar determinant and Gram complexity; a banded determinant candidate was rejected because this package already treats it.

The exact rectangular result in family 379 was selected over the alternative recent #SAT and thin-product results. No exhaustive search of the full million-byte RESULTS.md or all package proofs is claimed. The contribution is a partial solution of a specific question in a directly inspected paper, not a claim of worldwide publication priority.

## External literature screen

Web search phrases: `tensor network contraction exact arithmetic complexity rectangular matrix multiplication multi theta varying bond dimensions bottleneck cycle`; `tensor network contraction optimal arithmetic complexity theta graph heterogeneous bond dimensions matrix multiplication lower bound`; `tensor network contraction order unequal bond dimensions optimal contraction sequence weighted treewidth`.

- [Stoian, Milbradt, Mendl, On the Optimal Linear Contraction Order of Tree Tensor Networks, and Beyond](https://doi.org/10.1137/23M161286X): polynomial-time optimal linear contraction ordering for tree tensor networks; different objective and setting. The greedy argument here minimizes an exponent maximum for a two-hub schedule with monotonically decreasing total mode weight.
- [Juqiu Wang, Exponential time complexity for contracting tensor networks](https://doi.org/10.1093/comjnl/bxaf082), The Computer Journal 69 (2026), 613–626: graph-separator/graph-size algorithms, not fixed-topology exact rectangular arithmetic exponent laws. No #ETH lower bound from that paper is used here.

## Proof audit boundaries

- Lower restrictions use only original independent tensor entries; large intermediate batches are never assumed to pass through narrow paths.
- The direct-edge case is handled separately, avoiding a spurious triangular cost.
- The upper algorithm really reduces each oversized hub mode before using its reduced width in subsequent batches. At each minimum cut, the two halves contain all original matrix vertices exactly once.
- Cost monotonicity and one-coordinate Lipschitz property follow by restriction and block splitting, not numerical fitting.
- The greedy proof is for the maximum stage exponent with fixed cuts, not general contraction-order optimality. Its exactness certificate is sufficient, not necessary.
- All asymptotic arithmetic lower bounds are conditional on the declared rectangular identity; finite tests are not formal proofs or external peer review.
