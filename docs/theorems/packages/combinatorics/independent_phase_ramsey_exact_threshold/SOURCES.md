# Provenance and novelty audit

Retrieved using the GitHub connector from `VladimirReshetnikov/ProveIt`, branch `main`, December 2, 2026. The repository was read, not modified.

## Primary sources

- [Theorem package index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `8296a0f8ab14969a6409a2b3a0bf412afa739b73`.
- [Web theorem catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`. It records a pinned OpenAI revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
- [OpenAI web combinatorics index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/README.md), blob `2d4475fd5e61db943f918a120538dfcc2da480d4`.
- [Family 172: A classification of finite Euclidean Ramsey configurations](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/172-classification-of-finite-euclidean/172.1-a-classification-of-finite-euclidean.md), blob `29433da7d0712d0b2778f70900a8f2b2a465bef7`. Imported theorem: full-affine-span tensor criterion with identity spatial block and no separate constant-row/column normalization. Original pinned manuscript: [OpenAI](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026). [Lean scope documentation](https://github.com/openai/math/blob/main/lean/docs/172.md) describes upstream formalization; it was not rebuilt for this note.
- [Independent rotations and a sharp sampling-dependent Euclidean Ramsey threshold](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/independent_rotation_ramsey_2026-12-02/paper.tex), blob `42564787147c63f68091e751b1979acd94c40b69`. Its main theorem establishes the universal 18-point guarantee, 19-point AP obstruction, and positive interior-deletion examples. Its general result bounds the maximum size between Q+5 and Q+4k-1, and explicitly leaves the two-phase maximum at 19 or 20. Its dual lift and necessary obstruction lemmas are reviewed in this manuscript.
- [Single-phase frequency threshold package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/combinatorics/ramsey_frequency_threshold), related via the independent-rotation manuscript.

## New relative to the inspected source

1. The universal obstruction for every 20-element sample and exact maximum 19 for two phases.
2. Necessary and sufficient rational-function interpolation test at 19 points, including proof that any nonzero second-order dual matrix obstructs the lift for all positive algebraic radii.
3. All centrally symmetric 19-element index sets are non-Ramsey, not just arithmetic progressions.
4. Improved many-phase bound and stronger centrally symmetric obstruction. The main argument is elementary quotient interpolation; for two phases the essential new argument is the continuous confluent interpolation of the quotient space as the formal variables x and y merge.

## Scope of search

The main theorem and web catalog directory listings and their indexes were inspected. Other candidate directions inspected included the web entries 170, 171, 189, 159 and 160, and local mixed Ramsey, Ramsey multiplicity, triforce, sparse/canonical arithmetic Ramsey, metric universality, and independent-rotation packages. The full corpus was not audited. A targeted public web search for independent-phase Euclidean Ramsey sampling thresholds returned family 172 and related overview/formalization pages; it did not certify priority for this new theorem. See e.g. https://mathcommunity.github.io/oai-math-revised/papers/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026/ and https://open-math-atlas.com/famille/172-classification-of-finite-euclidean-ramsey-configurations . No global priority claim or peer review is asserted.

All cited catalog results are accepted under the user's premise. The manuscript supplies a proof of the new implications and explicitly distinguishes earlier results. No claim about the correctness of other unrelated catalog results is made.
