# Sources and dependency scope

Repository inspected with GitHub connector: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

Both the main directory and `web` were enumerated. The main README (blob c4826c82d0f16da3dd07dddd5b340ef095320d56) and web README (blob 7c6887e3d6f9ab18c41c51a935a7d66ac425dd01) were read. The catalog contains the vendor trees for Anthropic, OpenAI, and AxiomMath and separate Hexagon catalogs. The OpenAI index, selected theorem statements, and relevant ProveIt research packages were inspected. The large collection was not read exhaustively; no priority guarantee follows from this survey.

## Essential assumption

OpenAI Math, family 172, *A classification of finite Euclidean Ramsey configurations*, 23 September 2026, theorem `thm:classification`.

- Catalog: https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/172-classification-of-finite-euclidean/172.1-a-classification-of-finite-euclidean.md
- Pinned original: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026
- Lean scope: https://github.com/openai/math/blob/main/lean/docs/172.md

Only the stated tensor criterion is imported. The proofs of the local descent, DVR truncation bound, moment classification, and sharp constructions are supplied in the manuscript. No source Lean proof was replayed.

## Comparison with existing work

- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/combinatorics/ramsey_frequency_threshold — frequency-sumset threshold for integer samples, with local diagonal reduction and second-order obstruction. Here the question is instead an arbitrary order obstruction in symmetric unions, with exact moment classification and a universal degree-sensitive bound for rational-function input.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/combinatorics/ramsey-circle — rational translates, diagonal minors and circle thresholds.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/combinatorics/anchored_spherical_ramsey — generic anchored obstructions and transcendence-degree rigidity.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/combinatorics/ramsey_recognition_research — polynomial certificates, ideal decision procedure and Cauchy-name complexity.
- https://mathcommunity.github.io/oai-math-revised/papers/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026/ — secondary follow-up index, including work on six concyclic points and Möbius invariance; consulted for context, not used as a mathematical premise.
- https://hexagonmath.org/pdf/2611.00890v1#page=1 — Pálvölgyi, *Transitive sets and Graham's radius conjecture*, related work surfaced in targeted web search; not a dependency.

The targeted literature check was not systematic. The classical algebraic ingredients (faithful flatness, separability, Smith normal form over a DVR, and Lagrange interpolation) are standard. The proposed original contribution is their combination into the full intrinsic jet tests and sharp orbit moment hierarchy, not those ingredients individually.
