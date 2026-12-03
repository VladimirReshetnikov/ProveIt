# Source and dependency record

Inspected through the GitHub connector on the `main` branch, 3 December 2026. The following links point to the consulted catalog. Blob hashes shown below are those returned by the connector; a full repository snapshot hash was not retrieved.

## Essential input

- [OpenAI 379.6 — The matrix multiplication exponent is nine fourths](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md). Blob `03bd503e376165221cec01f6d41f6672a0232268`. Theorem `thm:square` states ω_F=9/4 over every field. Corollary `cor:tight` gives geometric border rank at least m^(9/4) at each size and asymptotic rank m^(9/4). The paper uses both statements over the real numbers: ordinary real rank is no less than geometric border rank; asymptotic rank provides division-free recursive algorithms. All other reductions are proved in the manuscript.
- Pinned upstream statement: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/intro.tex (catalog's source locator, lines 12–15 and 56–62). This pinned upstream file was linked by the inspected catalog; the upstream proof was not independently audited.

## Collection screening and neighboring results

- [Root README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `2be7fed86049642565e6cf6de3edf3e0537fade4`. Reports 347 research packages and 2380 statements; matrix-related package titles screened.
- [RESULTS.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md), blob `589b7d2213a9dbc2666c6f8ceb1c19c9a7eff5ed`. Retrieved; matrix-related lines screened selectively, not every theorem read.
- [web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`. Describes OpenAI, Anthropic, AxiomMath, and Hexagon catalogs.
- [OpenAI family index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/README.md), matrix-related entries screened. [Family 107](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent) and [family 379](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its) synopses consulted; only 379.6 is an essential input.
- [Hexagon complexity catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex), blob `ae5b0eff3dfa8c66ec0da52249b22a640444242e`. Matrix and tensor complexity entries screened.
- [Trace invariant complexity](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/trace_invariant_complexity), README read. It classifies rational trace expressions, including on ambient open sets of correlation matrices. The present theorem is on exact invariant level sets and requires new separated-edge paths.
- [Scalar matrix complexity](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/scalar_matrix_complexity_2026-12-01), README read. It uses third jets for banded scalar and Gram complexity; the present proof uses a direct rank argument for separated jets on a moment-constrained manifold.
- [Low rank product research](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/low_rank_product_research), README read; concerns rank-adaptive product recovery, not the present moment promise.
- [Fixed two-point spectrum permanent hardness](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/spectral_permanent_no_exceptions_2026-12-01), title screened; different target (permanent). No reliance on its proof.

## External comparison

Targeted web searches used the phrases “matrix multiplication complexity lower bound trace matrix powers trace ABC arithmetic circuit Baur Strassen,” “matrix valued cycle graph connection Laplacian holonomy trace powers closed walks spectral moments,” and “computational complexity spectral moments fixed matrix eigenvalues trace of powers matrix multiplication lower bounds correlation matrices.” Related references found include:

- https://doi.org/10.1093/qmath/haae030 — combinatorial spectral moments via closed walks.
- https://doi.org/10.1137/S009753970138462X — lower bounds for trace of three matrices in constant-depth circuits; general background on single-output matrix complexity.
- https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.63/LIPIcs.ESA.2026.63.html — tensor/partition rank and arithmetic circuit complexity, including classical trilinear matrix multiplication connections.

No exact predecessor for the specific first-unknown-moment promise was identified in this limited comparison. This is not an exhaustive literature review or priority certification. Neither peer-review nor independent verification of the catalogued theorem is claimed. No external references besides the assumed matrix multiplication result are required in the mathematical proof.
