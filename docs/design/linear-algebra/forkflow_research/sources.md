# Sources and dependency audit

Inspected through GitHub on 2026-12-03. Paths below are in `VladimirReshetnikov/ProveIt` unless specified; blob SHAs refer to the content retrieved, not commit SHAs. Links target the current main branch; the pinned OpenAI comparator link is separate.

## Catalog and design review

- [Theorem collection README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md): directory structure, package inventory, status of imported vs proved statements. The theorem and CS-package directory listings were inspected, with relevant fast-matrix entries selected. The full 393-package collection was not read end-to-end.
- [Web catalog README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`: vendor structure and snapshots; identifies the two Hexagon catalogs.
- [OpenAI theoretical-CS index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md), blob `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067`: family 379 and relevant algorithmic families.
- [Hexagon complexity catalog source](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex), blob `ae5b0eff3dfa8c66ec0da52249b22a640444242e`: screened for CS-related topics. No theorem from this separate catalog is needed.
- [Anthropic fine-grained algorithm statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md), blob `d7324932a038d53bf3eb03702dede6b15c693127`: AF-F14 and related selected-entry results considered, but not needed. In particular there is no N>=D^18 promise in ForkFlow.
- [Design README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/README.md), blob `7b713e602ef9df5500ed63ce1969ea09c8d093d2`: reviewed design families, particularly BranchInverse, BranchWood, SpectralJet, BranchRank, persistent collections, and correlation, polynomial, range-join and counting indexes.
- [BranchInverse](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/linear-algebra/BranchInverse_research/paper.tex), blob `a3e35652d8ad94f0f45610b01677b7b98cf0697d`: inspected parameter theorem, midpoint scheduler and bordered-factor update. ForkFlow adapts the scheduler with its proof, rather than calling this inverse backend; the compact real-time theorem is a named comparison.
- [BranchWood](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/linear-algebra/branchwood_persistent_matrix_inverse/paper.tex), blob `241d0c4ac9a9879bc7b0ddd64129b30b1e70af32`: inspected amortized update, query and retained-space bounds; explicitly distinguished from the worst-case claim.
- [Sparse chain complexity README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/sparse_chain_complexity/README.md), blob `44da9dfe91eac163356560a1a0b0038a97d24784`: distinguishes static output-sparse product problem from this dynamic interval problem; not a dependency.
- [Durable7 README](https://github.com/VladimirReshetnikov/Durable7/blob/main/README.md), blob `a8e25464f331843ffff78c4a2b03df86ef592d43`: reviewed immutable handle semantics, collection families, versioned ancestry and adversarial replay/complexity audits. No Durable7 code is needed or modified.

## Imported mathematical input

- [OpenAI 379.6 catalog statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), blob `03bd503e376165221cec01f6d41f6672a0232268`.
- [OpenAI 379 Lean coverage page](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md), blob `c2802f8ff071abfd34153f02e615880af1e6e360`: reports exact square, dual and rectangular exponent declarations. [Pinned comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean).
- [Exact rectangular exponent paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/exact_rectangular_matrix_exponents/exact_rectangular_matrix_exponents.tex), blob `6096ecba029f3947a73e111daf87ddf713a3b4f8`: explicit balanced rectangular formula f(beta)=2 for beta<=1/2; 1+beta+1/(4 beta) for 1/2<=beta<=1. Only upper bounds are used. This source also explains the earlier generic dynamic inverse exponent.

No external lower bound, ETH premise, RH/GRH premise or unverified implementation claim is needed. The parameterized theorem only requires a resumable quadratic-space multiplication kernel. The paper explains how fixed rational-shape formal bilinear exponents yield these kernels with arbitrary exponent slack. Strassen alone gives a separate unconditional subquadratic profile. The algebraic identity, branching scheduler argument, virtual query semantics, sensitivities and capsules do not depend on the claimed exponent.

## Prior literature checked

- P. Sankowski, *Dynamic Transitive Closure via Dynamic Matrix Inverse*, FOCS 2004, 509–517, https://doi.org/10.1109/FOCS.2004.25. The DAG path-sum inverse reduction is classical.
- J. van den Brand, D. Nanongkai, T. Saranurak, *Dynamic Matrix Inverse: Improved Algorithms and Matching Conditional Lower Bounds*, FOCS 2019, https://arxiv.org/abs/1905.05067.
- G. Goranci, A. Karczmarz, A. Momeni, N. Parotsidis, *Fully Dynamic Algorithms for Transitive Reduction*, ICALP 2025, https://doi.org/10.4230/LIPIcs.ICALP.2025.92. [HTML](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/html/LIPIcs.ICALP.2025.92/LIPIcs.ICALP.2025.92.html), Theorem 6.2 (ephemeral submatrix inverse query), Lemma 6.3 (acyclic path sums). These precedents rule out attributing the inverse identity or general block inverse queries themselves to ForkFlow.
- V. Strassen, *Gaussian elimination is not optimal*, Numerische Mathematik 13 (1969), 354–356, https://doi.org/10.1007/BF02165411.

This is a focused source review, not an exhaustive systematic literature search or a priority determination. The paper compares specified algorithmic guarantees rather than claiming a world record.
