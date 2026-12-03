# Source and scope ledger

Retrieved 3 December 2026 using GitHub connector; external literature was checked via web search. Statements in the repository are assumed correct as requested, not independently certified. The result uses one imported numerical theorem, AF-F14. The dynamic transfer proofs are supplied in the paper.

## Direct dependency

- [ProveIt AF-F14, Corollary 26](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md#AF-F14-corollary-26--the-concrete-online-and-offline-bounds), fetched blob `d7324932a038d53bf3eb03702dede6b15c693127`. For outer dimension L >= d^18, the integer thin matrix product entry oracle has O(L^2/d^0.063) preprocessing and space and O(d^0.437) query time. The paper pads the outer dimension, not the coordinate intervals, and uses the word-RAM magnitude convention.
- [ProveIt accompanying Lean coverage](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/lean.md), fetched blob `8ccd3f6af117b181a395f2884aa0703aa3a41c`. Links `wordRam_corollary_26` and `wordRam_corollary_26_wanted` to [upstream Lean file](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec4/Corollary26.lean). The upstream formalization was not rebuilt here.
- [Alman and Vassilevska Williams, arXiv:2610.06783v1](https://arxiv.org/abs/2610.06783v1), 5 October 2026.

## Repository screening and prior designs

- [Theorem inventory](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems): README and RESULTS index, CS headings and selected package statements screened; not a proof audit of every package.
- [Web subtree](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web): web README, OpenAI CS index, Anthropic fine-grained statements and Lean index, and Hexagon complexity catalog LaTeX reviewed. The paper specifically uses AF-F14 rather than making an inference from a matrix multiplication rank exponent.
- [Design inventory](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/design): eight design entries screened (BranchInverse, BranchWood, dynamic pseudoinverses, hot-endpoint snapshots, landmark Gram, weighted pairwise-sum quantiles, orthogonal path quantiles, PSCI). The fetched README blob was `3e373f34d0a6dd33faf867cbe6995d57e5fd90b3`. The branch may evolve.
- [Landmark Gram index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/landmark_gram_index/paper.tex), blob `9b5d428bfd190f57b73e472debf70fa686d8235c`: reuses midpoint landmark marking and the idea of sealed and pending landmarks. Prior design's operation is whole-vector inner product; new work adds multiscale coordinate intervals, an anchor-based coordinate correction tree, a block-prefix bridge with epoch accounting, range algebra, and weighted selection.
- [Hot-endpoint compressed snapshots](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/hot_endpoint_compressed_snapshots_2026-12-03/paper.tex), blob `7e4a31762891a203f9cf4d63fe92e8a1c3744221`: related static-oracle dynamization, but mutable endpoint/weight model rather than fully persistent vector histories.
- [The static complexity of fully persistent sparse products](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research/paper.tex), blob `1692636e81854ec0bdc317f1c8acbf4ff18827d6`: offline histories and static product queries; relevant conceptual antecedent but does not provide the new online range-selection structure.
- [Durable7](https://github.com/VladimirReshetnikov/Durable7): README and proposal directory inventory reviewed. Fixed-length persistent vectors, checkpoint-differential collections, and ancestry arenas motivated the interface. No production port is included.

## Literature and scope

- [Driscoll, Sarnak, Sleator, Tarjan (1989), Making data structures persistent](https://doi.org/10.1016/0022-0000(89)90034-2): classic persistence context.
- [Lipták, Masillo, Navarro (2026), A textbook solution for dynamic strings](https://www.sciencedirect.com/science/article/pii/S0304397526000058): related but different string operations; no claim that first mismatch or LCP alone is improved.
- [MIT CSAIL seminar, 1 December 2026, wider thin-product data structures](https://www.csail.mit.edu/event/subquadratic-time-matrix-multiplication-data-structures-beyond-dual-exponent-applications): context only; no numerical theorem imported from the announcement.

The explicit interval landmark-table and unfrozen pair-tree baselines are specified and analyzed in the paper. They are not presented as a comprehensive classification of the literature. The claimed improvement is a proved comparison against those architectures and direct scanning, subject to the imported oracle, not a certified worldwide record. There is no independent formal verification of the new proofs.
