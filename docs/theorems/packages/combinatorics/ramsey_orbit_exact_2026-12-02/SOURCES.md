# Source inventory and dependencies

Read through the GitHub connector, branch `main`, on 2 December 2026. Git blob identifiers are supplied where directly retrieved. Review was targeted, not a claim to have read every statement in the very large catalog.

## Essential mathematical input
- [OpenAI family 172.1 catalog statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/172-classification-of-finite-euclidean/172.1-a-classification-of-finite-euclidean.md), blob `29433da7d0712d0b2778f70900a8f2b2a465bef7`.
- [Family 172 Lean scope](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/172-classification-of-finite-euclidean/lean.md), blob `bb334138fe3874d113756fa3c9286d6ca086e498`.
- [Original pinned manuscript](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026).
- [Comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EuclideanRamsey.lean). No fresh Lean replay was performed.

## Closest ProveIt antecedent
- [Independent rotations and a sharp sampling-dependent Euclidean Ramsey threshold](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/independent_rotation_ramsey_2026-12-02/paper.tex), blob `42564787147c63f68091e751b1979acd94c40b69`. Its theorem proves all samples through 18 are Ramsey, none from 21 onward, consecutive 19 fail and particular nonconsecutive 19 succeed. It explicitly leaves size 20 and other size-19 samples open. The local-ring second-jet argument is reproduced in the new manuscript; the exponential degeneration and odd-coefficient test are new derivations.
- [Ramsey metric universality](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/ramsey_metric_universality/paper.tex), blob `b9bcf7ac09a6b2f5e8a8faf6f582d64041c666e2`, related field-descent method.

## Catalog screening
- [Root README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `8296a0f8ab14969a6409a2b3a0bf412afa739b73`.
- [Web README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`.
- [OpenAI web index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/README.md), Ramsey-related family listings.
- Root `highlights.tex`, `proveit_consequential_results.tex`, and web `hexagon_catalog.tex`: relevant excerpts inspected. Family 170 and 171 summaries, mixed Ramsey, arithmetic Ramsey, Ramsey multiplicity and triforce packages were also screened. They are not used in the proof.

## Novelty check
Targeted web queries on two independent rotations, 19-point central symmetry, sampled trigonometric moment curves and Euclidean Ramsey thresholds located the original family 172 result but no matching classification. This is not exhaustive; it supports only a provisional novelty assessment. The closest retrieved paper itself identifies the two gaps solved here.
