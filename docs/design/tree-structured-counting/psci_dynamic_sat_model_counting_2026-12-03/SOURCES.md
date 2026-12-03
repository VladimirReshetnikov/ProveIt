# Source inspection and dependency ledger

Accessed December 3, 2026 through the GitHub connector. The following files
were inspected (at least their relevant sections), not merely inferred from
package titles. SHA values are Git blob IDs returned by the connector.

## Main theorem collection

Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

| Path relative to docs/theorems | Blob SHA | Use |
|---|---|---|
| README.md | f899b9363c19f6536bd95c0d1d66e40dbb6a55f9 | CS package survey; 387 packages, 200 in theoretical CS at inspection |
| RESULTS.md | 93245ab1f3ff874b7379cdb8678769509ffd2299 | Targeted result screening |
| web/README.md | 7c6887e3d6f9ab18c41c51a935a7d66ac425dd01 | Vendor snapshot and organization |
| web/hexagon_complexity_catalog.tex | ae5b0eff3dfa8c66ec0da52249b22a640444242e | Recent algorithmic result survey (especially C01) |
| web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md | 5c346ed84c9aad974741786ddb47d6bb79bf68f1 | **Premise A**, AF-E01, uniform subexponential exact k-CNF counting |
| web/openai/theoretical-computer-science/README.md | 40b5c60b1e36e1288be84d5cc0bc0a0b2b353067 | OpenAI CS result family index |
| web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/107.1-an-upper-bound-of-9-4-for-the-matrix.md | a724fc011f4ff461bb242f47c2955148c99787ce | **Premise B**, exact complex rank exponent <=9/4 |
| web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md | not recorded | Screened AF-F12/14/15 and thin-product index; not a premise |
| packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research/README.md | f9b81f6e26129ded9a8ae2f5733096378aa72842 | Related persistent query package, different operation |
| packages/theoretical-computer-science/fast-matrix-algorithms/quantile_product_research/README.md | 63e702414a02068ca3fccb5585ed6c30cd7db383 | Related static query index |
| packages/theoretical-computer-science/fast-matrix-algorithms/weighted_range_quantile_research/README.md | b5ca9e2bb349d459aa732632892af0cf6c16d27e | Related orthogonal query package |
| packages/theoretical-computer-science/fast-matrix-algorithms/dynamic_pseudoinverse_results_2026-12-02/README.md | 9d150bddc3871de048b596a679193c9b058ff50a | Related dynamic matrix maintenance |
| packages/theoretical-computer-science/fast-matrix-algorithms/online_matrix_latency_complexity/README.md | 2dd7649c2892d3202713daa92fa49187b8f37e74 | Related streaming lower bounds |
| packages/theoretical-computer-science/fast-matrix-algorithms/exact_rectangular_matrix_exponents/exact_rectangular_matrix_exponents.tex | 6096ecba029f3947a73e111daf87ddf713a3b4f8 | Screened rectangular exponent claims; not needed |

## Upstream premise locators (pinned in catalog)

- Anthropic AF-E01: https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean
- OpenAI 107.1: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Matrix-Multiplication-Nine-Fourths-October-2-2026/build/paper.tex

The catalog states AF-E01 for duplicate-free bounded-width CNFs with all
variables occurring and at least two clauses. Degenerate formulas, free
variables and conditioning are handled explicitly in the new paper. The
complex tensor rank bound in 107.1 is used only for the optional matrix
backend, via an algebraic coefficient argument. Neither imported result was
independently verified. The main SAT and residue theorems need only AF-E01.

## Targeted prior-work search

- Delcher, Grove, Kasif, Pearl, logarithmic-time updates and queries in
  probabilistic networks: https://arxiv.org/abs/cs/9602102
- Korhonen, Dynamic Treewidth in Logarithmic Time (FOCS 2025):
  https://arxiv.org/abs/2504.02790
- Earlier dynamic treewidth work: https://arxiv.org/abs/2304.01744
- Chakraborty, Kanesh, Meel, On approximability of propositional model
  counting: https://doi.org/10.1016/j.tcs.2026.115930
- Hybrid/nested treewidth DP and model counting:
  https://doi.org/10.1016/j.artint.2022.103810
- Incremental model counting (DynaMC), thesis by Wei Li:
  https://cs.uwaterloo.ca/~vanbeek/Publications/wei_li.pdf
- Thin-product data-structure antecedent, Alman and Vassilevska Williams:
  https://arxiv.org/abs/2610.06783

Only public abstracts and relevant web search excerpts were used for the
prior-work screen. Existing tree inference, tree contraction, path copying,
weighted counting, and hybrid solving are not claimed as new in isolation.
The demonstrated improvement is against explicit assignment-table algorithms
under the fixed-decomposition model, and the specific conditional synthesis
is a candidate research contribution. An exhaustive priority search remains
open. No claim of a world-record general dynamic SAT bound is made.
