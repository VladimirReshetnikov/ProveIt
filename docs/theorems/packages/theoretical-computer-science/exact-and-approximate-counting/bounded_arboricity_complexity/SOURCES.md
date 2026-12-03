# Sources and dependency audit

Inspected using the GitHub connector on 2 December 2026:

- Main theorem catalog: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems (README blob `e4298dfad69400ce6ed893f48ef73fa7d97d2d56`).
- Web catalog: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web (README blob `985b403abcdc6749a166aefe6a974b19fb85d911`). Both the OpenAI and Anthropic theoretical computer science indexes were inspected. The selected dependency is OpenAI 378.1, not merely an assertion of ETH failure.
- https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time/378.1-the-exponential-time-hypothesis-is-false.md (blob `734300dc2f30bd148ece70919487e8c6d89cd921`).
- Exact source theorem: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex (blob `80389ac39d987133b71b2ddc2593e6fcdd99871a`), label `thm:tensor-contraction`. Its bipartite, degree, coefficient-ring, time and space assumptions are explicitly restated in the manuscript. Sole nonclassical premise.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/degree_constrained_forests (read `forest.tex` and README): source of the block sign and marked functional-digraph cancellation ideas.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/connected_counting_research and `quadratic_sparsification_research`: inspected README for scope comparison; not imported as assumptions.
- https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md: inspected AF-E01, not needed for final proof.

Closest public prior art found by a targeted web search:

- Mengyang Wu and Minghao Wang, *Counting Feedback Vertex Sets of All Sizes in Subexponential Time, Conditionally*, 2 November 2026, https://arxiv.org/abs/2611.02548. Abstract and Theorems 1 and 8 as reported in searchable excerpts: exact induced forest size/component counts with exponent `O(n (log log n)^2/sqrt(log n))`, stronger than the h=0 specialization in this note. The paper credits their whole-edge forest identity, sparse parity filtering and disjoint high-degree branching. Full proof not independently audited. This prior work is not required as a premise of the new reductions.

Search terms included exact induced forest/feedback vertex set counts, bounded arboricity vertex deletion, pseudoarboricity and pseudoforest vertex deletion, and exact few-cycle pseudoforest counts. This was a targeted check, not an exhaustive literature review. The repo was surveyed at catalog/index level and selected related manuscripts were inspected; not all 2,899 web entries were read.
