# Source audit and dependencies

Read using GitHub repository access on December 3, 2026. URLs below point to the
main branch; the blob SHA records the specific inspected version where available.

## Direct algorithmic dependencies

1. OpenAI family 107.1, [An Upper Bound of 9/4 for the Matrix Multiplication Exponent](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/107.1-an-upper-bound-of-9-4-for-the-matrix.md), blob `a724fc011f4ff461bb242f47c2955148c99787ce`. Accepted exact arithmetic/rank exponent over the complex numbers. The paper uses only its upper bound, and supplies a fixed-number-field justification of word-time arithmetic.
2. OpenAI family 379.6, [The Matrix Multiplication Exponent Is Nine Fourths](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), blob `03bd503e376165221cec01f6d41f6672a0232268`. Corroborating catalog entry; its lower bound is not needed.
3. Assadi and Shah, [An Improved Fully Dynamic Algorithm for Counting 4-Cycles in General Graphs Using Fast Matrix Multiplication](https://arxiv.org/abs/2504.10748), [published DOI](https://doi.org/10.1145/3725228), PODS 2025. The parameterized dynamic construction, not the numerical exponent alone, is imported. Relevant parameter constraints: equations (2), (5)–(11), warm-up, phase processing and general graph reduction. Not independently reproved or implemented.
4. [Sparse Four-Cycle Counting and All-Edge Sensitivity](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/four_cycle_research), paper.tex blob `3af2b587865de880aaa72f2274dd88f65f57319a`, README blob `140d7c96775a005bf7fc74e8a8a7742a63debd55`. Static deterministic sparse bound (13−sqrt(19))/6, under rectangular multiplication assumption. Used for adaptive static path and audit, not for the update exponent.
5. Hanauer, Henzinger, Hua, [Fully Dynamic Four-Vertex Subgraph Counting](https://doi.org/10.4230/LIPIcs.SAND.2022.18), SAND 2022. Comparison baseline, not a dependency.

## Catalog and integration review

* [ProveIt theorem README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `3fc49f68cb0b21a621c63723ffae29fcd0d97249`; `RESULTS.md` screened selectively, including static four-cycle work.
* [Web catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web), including OpenAI and Anthropic theoretical-CS directory indexes. AxiomMath's available material was on number theory, not used in this proof.
* [Design catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/README.md), blob `3df24a446d37edc88a0b3fe284999be1fd40032e`; directory and indexed descriptions screened to identify related work. ZIP-only designs were not unpacked or fully audited.
* [Durable7 README](https://github.com/VladimirReshetnikov/Durable7/blob/main/README.md), blob `a8e25464f331843ffff78c4a2b03df86ef592d43`, and [data structure catalog](https://github.com/VladimirReshetnikov/Durable7/blob/main/docs/reference/data-structure-catalog.md), for the immutable-snapshot and graph-collection interface. No integration or changes were made.

The sources are accepted as instructed. The construction establishes conditional
asymptotic bounds, exact API semantics and reductions, rather than claiming to
certify the accepted research, reproduce a fast arithmetic implementation, or
exhaust the novelty literature. The static and dynamic dependencies are distinct.
