# Sources and provenance

Reviewed 3 December 2026 through the GitHub connector and a targeted literature search. The catalog survey was selective, focused on computer science, and included the `web` subtree; it was not an exhaustive independent verification of all proofs. The task stipulates acceptance of the claimed mathematical results. The paper states the particular inputs it actually needs, and proves the new reductions separately.

## ProveIt

The following are repository paths under [ProveIt/main](https://github.com/VladimirReshetnikov/ProveIt/tree/main). The hashes are Git **blob** IDs returned during inspection, not commit IDs.

| File | Blob SHA | Role |
|---|---|---|
| [docs/theorems/RESULTS.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md) | `56a1252fa3cdd7d608c9c3f40c0ebde6f7c10cc5` | Local CS theorem index, including persistent sparse products, matrix latency, and exact rectangular exponents |
| [docs/theorems/web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web theorem catalog |
| [docs/theorems/web/hexagon_complexity_catalog.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex) | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Survey of complexity results |
| [docs/theorems/web/openai/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/README.md) | `e84ae7fcba24a0c52f416bd52dd1fcea0909170d` | OpenAI theorem inventory |
| [OpenAI family 379, lean.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md) | `c2802f8ff071abfd34153f02e615880af1e6e360` | Main imported rectangular multiplication result |
| [Anthropic fine-grained algorithms README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/README.md) | `72880a51f6123ded2b31dc7c9f5ce474ef269673` | Context for CS survey; not an input to the main theorem |
| [docs/design/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/README.md) | `3e373f34d0a6dd33faf867cbe6995d57e5fd90b3` | Survey of existing data structures |
| [BranchWood paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/branchwood_persistent_matrix_inverse/paper.tex) | `241d0c4ac9a9879bc7b0ddd64129b30b1e70af32` | Compact-profile inverse backend |
| [BranchWood README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/branchwood_persistent_matrix_inverse/README.md) | `e9d457ffb3d130a751de5b8ae2f47ab1c2a603e7` | Backend summary |
| [BranchInverse paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/BranchInverse_research/paper.tex) | `a3e35652d8ad94f0f45610b01677b7b98cf0697d` | One-scale persistent inverse comparison |
| [BranchInverse README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/BranchInverse_research/README.md) | `ac06a97d7b34f27031607c79eab126c198fd193a5f` | Backend summary |

The [local exact rectangular exponents package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/exact_rectangular_matrix_exponents) is indexed in RESULTS.md. The catalog links [the pinned OpenAI formal statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131) and [proof source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean). The manuscript imports the formal upper bound, not a claim that the Lean proof was independently checked in this session.

## Durable7

[Durable7 README](https://github.com/VladimirReshetnikov/Durable7/blob/main/README.md), blob `a8e25464f331843ffff78c4a2b03df86ef592d43`. Motivation for immutable version handles, branching and structural sharing. No dependence on specific Durable7 code; no changes to the repository.

## External literature

- [van den Brand, Nanongkai, Saranurak, Dynamic Matrix Inverse (FOCS 2019)](https://arxiv.org/abs/1905.05067), Theorem 4.2, Section 7 and Appendix C: the parameterized inverse bound and known rank-regularization idea. The paper uses the parameterized bound, not just its original decimal exponent.
- [van den Brand, Kumar, Zhang, Dynamic Rank, Basis, and Matching (ICALP 2026)](https://doi.org/10.4230/LIPIcs.ICALP.2026.45), [preprint](https://arxiv.org/abs/2605.09917): existing rank-sensitive update bounds and additional basis functionality. The comparison is to the published numerical exponent, not a lower bound.
- [Dietz, Fully Persistent Arrays (1989)](https://doi.org/10.1007/3-540-51542-9_8): persistence is an established technique, not a new discovery here.
- Additional classical rank, elimination, matching, polynomial-identity and persistence references appear in the paper's bibliography.

## Scope

The manuscript's contributions are the particular bounded-switch nonsingular completion, shared sparse-sketch pair-query analysis, persistent assembly, and conditional complexity profiles. A targeted prior-art review does not establish absolute novelty. The test code implements a dense classical inverse backend; it is not a reproduction of the accepted fast kernels. All references are scholarly context, not a claim of peer review or independently verified imported results.
