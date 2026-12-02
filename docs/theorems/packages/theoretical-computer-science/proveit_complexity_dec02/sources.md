# Source provenance and dependency audit

Accessed December 2, 2026 through the GitHub connector. The ProveIt catalog was read from `main`; the Git blob identifiers below record the specific retrieved content when available. The upstream web catalog identifies its December 1, 2026 snapshot commits. No binary upstream PDF was needed: the Markdown theorem statements and exact Lean interface were inspected directly.

## ProveIt directories inspected

Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

| File or directory | Git blob SHA (if available) | Role |
|---|---|---|
| `docs/theorems/README.md` | `e4298dfad69400ce6ed893f48ef73fa7d97d2d56` | Main package index; screened TCS and adjacent tensor research. |
| `docs/theorems/RESULTS.md` | `c3b43e6ee19078c72d1bd8367a73023faf80437f` | Beginning and organization inspected; not read exhaustively. |
| `docs/theorems/web/README.md` | `985b403abcdc6749a166aefe6a974b19fb85d911` | Web source snapshot and organization. |
| `docs/theorems/web/openai/theoretical-computer-science/README.md` | — | Family index. |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md` | `c2802f8ff071abfd34153f02e615880af1e6e360` | Input M; exact rectangular exponent and its formal model. |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | Printed square theorem and rectangular inequalities; does not by itself imply Input M. |
| `docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md` | `d7324932a038d53bf3eb03702dede6b15c693127` | Input A: AF-F08, AF-F10, AF-F16, AF-F17. Comparison AF-F09, AF-F11, AF-F22. |
| `docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md` | — | Inspected for alternative research directions; not used. |

Direct catalog links:
- [Exact exponent Lean scope](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md)
- [Anthropic fine-grained statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md)

Other web entries inspected during screening include 107 (square/rectangular multiplication), 120 (exact matching), 130 (Fourier), 138 (Subset Sum), 142 (polynomial factorization). The exact exponent is taken specifically from family 379's Lean scope, not inferred from an earlier square-only upper bound.

## Pinned upstream Input M

OpenAI/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`:
- [ComparatorChallenges/MatrixExponent.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean): `FormalCorrect`, `FormalAdmissibleExponent`, `formalOmega`, `rectangular_exponent`. The challenge file contains statement placeholders. It defines exactly the division-free arithmetic circuit model used here.
- [OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean), blob `c0a1bc6519c86e87e9672b3cdf7b8e766acd3a37`: actual linked declaration `OAI.LinearAlgebra.SpectralBooks.rectangular_exponent`. The declaration rewrites to the imported integral exponent formula. The transitive imports were not independently audited or built. We accept the claimed result as instructed.
- [The matrix multiplication exponent is nine fourths](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026).

Anthropic/formal-math is pinned by the web catalog to `487d55985d80f85f6b749248c513ec43eae38336`. Input A uses the complete catalogued AF-F08/10/16/17 statements, with the word-RAM hypotheses preserved. The original algorithms are not reproduced.

## Targeted overlap screen

The following ProveIt local packages were consulted (root `docs/theorems/packages/theoretical-computer-science/`):
- `four_cycle_research/paper.tex`, blob `3af2b587865de880aaa72f2274dd88f65f57319a`: graph four-cycle count and automatic differentiation, not arbitrary local tensor networks.
- `ProveIt_Asymptotic_Complexity_2026-12-01/README.txt`, blob `7754fa733d0fa43699e0fd7167c22eedee0ed7d4`: tensor-product linear transforms and simple path counting.
- `proveit_asymptotic_complexity_2026-12-01_2/README.txt`, blob `0f40d6554c50bda46b61e8084f19037afab850b0`: low-rank Gaussian normalization, scalar derivative reduction, and thin-product witness data structures.
- `model_checking_tropical_shapley_apsp_2026-12-01/README.md`, blob `7aad73262488efc5d10e93c497d4ab3ba84e8ba3`: sharper APSP bounds for polylogarithmic weights and related consequences, not the present polynomial-weight parameter certificate.
- Dense CNF and mixed circuit packages were screened for alternative directions. No new result here uses them.

Targeted GitHub searches (`cactus tensor contraction`, `theta tensor network contraction`, `matrix chain multiplication`) and external web searches for contraction complexity, graph line-graph treewidth, and matrix-chain lower bounds did not surface the stated exact block formulas. Classical graph decomposition and reverse differentiation are known tools. Relevant literature: Markov and Shi, *Simulating quantum computation by contracting tensor networks*, https://arxiv.org/abs/quant-ph/0511069; Wang, *Exponential time complexity for contracting tensor networks*, https://doi.org/10.1093/comjnl/bxaf082; Baur and Strassen, *The complexity of partial derivatives*, TCS 22 (1983), 317–330. The paper identifies the differences in parameter regime and model. This is not an exhaustive novelty/priority audit.

## Proof dependency map

- Input-size bound, reverse differentiation, trilinear trace equivalence, articulation law: elementary formal polynomial arguments; no imported nonclassical theorem.
- Exact cycle and multi-theta identities in terms of `omega_F`: elementary upper algorithms and direct partial-identity specializations, independent of numerical Input M.
- Explicit exponents and phase law: substitute Input M.
- Integer upper bounds: fixed-base bilinearization of Input M over Q, exact modular arithmetic, polynomial identities.
- Exact Triangle: AF-F16/17 and AF-F08, plus exact rational certificate. Strassen's rank-seven upper bound suffices for reduction overhead. AF-F10 transfers to 3SUM/min-plus/APSP. The clique transfer is a direct grouping identity.

The evidence supports conditional mathematical deductions, not independent verification of upstream correctness or worldwide publication priority.
