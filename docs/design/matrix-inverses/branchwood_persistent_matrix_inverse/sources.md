# Source ledger

Reviewed via GitHub on 3 December 2026. The local catalog files were fetched from `main`; blob SHAs identify the exact fetched contents where recorded. The upstream OpenAI/Anthropic catalog explicitly names pinned repository snapshots. The paper takes the requested mathematical inputs as assumptions and does not independently build upstream Lean. The review was targeted to relevant CS material, not exhaustive over all families.

## ProveIt: local and web catalogs

- [Local theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `f899b9363c19f6536bd95c0d1d66e40dbb6a55f9`. Read the introductory scope and theoretical-CS package rows, especially fast matrix algorithms, persistence, matrix functions, and algebraic complexity.
- [Web catalog README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`. Describes vendor snapshots, theorem coverage, and Hexagon catalogs.
- [OpenAI theoretical-CS index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md), blob `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067`. Screened for data-structure implications.
- [Anthropic fine-grained algorithms statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md), blob `d7324932a038d53bf3eb03702dede6b15c693127`. AF-F03, AF-F12, AF-F14 and related thin-product query results examined as an alternate approach, not used in the final proof.
- [Hexagon complexity catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex). Section headings and selected CS profiles screened; no theorem imported from this file.
- [Family 107 matrix multiplication](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/README.md), blob `af6e1b356b16e71df4f48c36dcfad0907cc6c7a7`. Earlier upper bounds, not the source of the full rectangular formula.
- [Family 109 integer multiplication](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/109-integer-multiplication-below/README.md), blob `eda6fee43f55511285b5058c80dd6e51ec42ccd7`.
- [Family 130 exact Fourier transforms](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/130-exact-fourier-transforms-below/README.md), blob `3b95c9c2ca80857aeaefeb0e68bfe2900287e7e7`. Families 109 and 130 screened as alternatives.
- [379.6 square exponent manuscript statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), blob `03bd503e376165221cec01f6d41f6672a0232268`. Square theorem and dual lower bound.
- **[379 Lean scope, matrix multiplication subsection](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md)**, blob `c2802f8ff071abfd34153f02e615880af1e6e360`. The complete rectangular formula in this file is the exact imported assumption for the main numerical bound. Only the upper direction is required. The linked upstream source is [ExactExponent.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean), declaration `OAI.LinearAlgebra.SpectralBooks.rectangular_exponent`; the catalog links [the formal statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131). The pinned upstream proof was not rebuilt.
- [Highlights, Entry A04](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/highlights.tex). Cross-checked the full rectangular formula and links to source.
- [Existing dynamic inverse exponent package](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/exact_rectangular_matrix_exponents/exact_rectangular_matrix_exponents.tex), blob `6096ecba029f3947a73e111daf87ddf713a3b4f8`. Its one-scale balance equation is a comparison point, not a new claim in BranchWood.
- [Existing persistent sparse products paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research/paper.tex), blob `1692636e81854ec0bdc317f1c8acbf4ff18827d6`. Read its abstract, main statements and dyadic compiler. The fixed-history problem differs from this online inverse index.

## Durable7

- [README](https://github.com/VladimirReshetnikov/Durable7), blob `a8e25464f331843ffff78c4a2b03df86ef592d43`. Reviewed collection list and persistence semantics.
- [Proposal directory](https://github.com/VladimirReshetnikov/Durable7/tree/main/docs/proposals). Listed proposal titles; no matrix inverse proposal among those listed.
- [Complexity-parity remediation](https://github.com/VladimirReshetnikov/Durable7/blob/main/docs/reviews/complexity-parity-remediation-status-2026-08-07.md), blob `7dae54272629d7ca517850f1cdf9510d9f3069db`. Consulted for the importance of adversarial replay and measurable guarantees.

## External prior art

- P. Sankowski, Dynamic transitive closure via dynamic matrix inverse, FOCS 2004, 509–517.
- J. van den Brand, D. Nanongkai, T. Saranurak, [Dynamic Matrix Inverse: Improved Algorithms and Matching Conditional Lower Bounds](https://arxiv.org/abs/1905.05067), FOCS 2019. Known multi-level algebraic dynamic inverse algorithms. Not a claim of novelty of Woodbury batching or of the best ephemeral exponent.
- J. R. Driscoll, N. Sarnak, D. D. Sleator, R. E. Tarjan, [Making data structures persistent](https://doi.org/10.1016/0022-0000(89)90034-2), JCSS 1989.
- P. F. Dietz, [Fully persistent arrays](https://urresearch.rochester.edu/institutionalPublicationPublicView.action?institutionalItemVersionId=5260), WADS 1989.
- J. R. Bunch, J. E. Hopcroft, [Triangular factorization and inversion by fast matrix multiplication](https://hdl.handle.net/1813/6003), Math. Comp. 1974 (technical report 1972).
- M. A. Woodbury, Inverting modified matrices, Memorandum Report 42, Princeton, 1950.

The external search was targeted. No claim is made that all possible persistent dynamic-inverse structures or recent advances have been exhaustively compared. The explicit same-model one-level comparison and retained-space comparison in the paper are the verified improvement claims.
