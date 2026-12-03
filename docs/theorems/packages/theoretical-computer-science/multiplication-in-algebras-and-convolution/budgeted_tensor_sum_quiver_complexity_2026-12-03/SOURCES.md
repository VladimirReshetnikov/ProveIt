# Sources and assumption ledger

Inspected on 3 December 2026 through the GitHub connector. Repository: https://github.com/VladimirReshetnikov/ProveIt . All paths below are under `docs/theorems` on the inspected `main` branch. Blob SHA identifies an individual retrieved text, not a commit or an independently verified proof.

| Path | Retrieved blob SHA (where recorded) | Use |
|---|---|---|
| `README.md` | `a374425f83fd7c6d09a6801251ec96fa0ae5bcd5` | Main index and related package screening |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Vendor catalog scope, source snapshot |
| `web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md` | `220829f364c2ef0ddac333f1f611fa5f50fc1535` | Input R, exact rectangular arithmetic exponent |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | — | Square exponent and rank statements; corroboration of stated premise |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md` | — | Background tensor geometry; not an additional assumption |
| `packages/theoretical-computer-science/asymptotic_sum_formula/paper/paper.tex` | `7fab5eef0c437e5b5d4e0fdb051f63b4f440f40c` | Input S: support function (Theorem 1.1), exact sum formula (Theorem 1.2) |
| `packages/theoretical-computer-science/heterogeneous_matrix_batches/README.md` | — | Comparison: sharp general logarithmic amortization |
| `packages/theoretical-computer-science/proveit_complexity_results_2026-12-02/algebra/paper.tex` | `476fccd441f111dd0195e9e001f50205a6e6adfc` | **Existing** square-zero radical profile; earlier frontier already implies the sigma-only curve |
| `packages/theoretical-computer-science/path_algebra_complexity_2026-12-02/paper.tex` | `9b7b4f2a6081e10eb08876a339c1163aa067c296` | Weighted acyclic path-algebra complexity; stronger large-height acyclic regime |
| `packages/theoretical-computer-science/path_algebra_instance_law/paper.tex` | `085bbc79809f293f533b21f77bd61d448cace76d` | Heavy-chain instance law comparison |
| `packages/theoretical-computer-science/path_algebra_instance_law_2/paper.tex` | `c727938c4000410cd077a5f4d7356cef3cbfd461` | Alternative instance law comparison |
| `packages/theoretical-computer-science/sparse_chain_complexity/paper.tex` | `5055ed38e8ac54e159c3be531369aace0ed68cfd` | Different unknown sparse-output problem |
| `web/hexagon_catalog.tex` | `84d8803d9dfe222bf84535cf7d153ce71ee63067` | Targeted algebra terminology scan |
| `web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Targeted complexity terminology scan |

## Pinned upstream source

The web catalog pins OpenAI/math to commit `3344da59991ed94f9ba711217b29c1d760badfa6`.

- https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md
- https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean

The exact rectangular arithmetic exponent and equivalent asymptotic rank law, and the direct-sum support formula, are the only recent numerical/tensor-rank premises. The derivation does not require a new proof of them. The closed-form optimization and all reductions are supplied in the manuscript.

## External literature search and novelty boundary

Targeted searches for radical-square-zero multiplication tensor complexity, quiver algebra asymptotic rank, and bilinear complexity with nonzero radical returned related classical algebra complexity and recent asymptotic rank work, rather than an identical aggregate monomial budget theorem. Examples of nearby context are:

- `https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html` (Alman and Li, *Asymptotic Rank Speedup Theorems, Revisited*).
- `https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.11/LIPIcs.CCC.2026.11.html` (*Beyond Bilinear Complexity: What Works and What Breaks with Many Modes?*).
- `https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.63/LIPIcs.ESA.2026.63.html` (*Partition Rank and Algebraic Circuit Lower Bounds*).

These sources were not used as numerical premises. Search results alone cannot establish historical priority. The proposed novelty is specifically the aggregate monomial-budget rank envelope, one-block extremality under quadratic budgets, and their exact four-budget path-layer consequences. The earlier square-zero phase is explicitly credited, not republished as a new theorem. No repository write was made.
