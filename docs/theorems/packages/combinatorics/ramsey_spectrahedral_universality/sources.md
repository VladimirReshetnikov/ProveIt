# Source provenance

Accessed on 2 December 2026 via the GitHub connector:

- Main theorem directory: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems
  - `README.md` blob `8296a0f8ab14969a6409a2b3a0bf412afa739b73` (289 packages at retrieved snapshot).
  - `RESULTS.md` blob `87427f4266b832cbd21815bf629cc95c2c2de6d3` (catalog screened for relevant statements).
- `web/README.md` blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`: vendor catalog structure and scope. Also inspected the OpenAI combinatorics index and selected Ramsey families, and screened `web/hexagon_catalog.tex` (blob `84d8803d9dfe222bf84535cf7d153ce71ee63067`) for Ramsey-related entries.
- **Immediate predecessor:** [Universality of Euclidean Ramsey metric cones](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/ramsey_metric_universality/paper.tex), blob `b9bcf7ac09a6b2f5e8a8faf6f582d64041c666e2`. Its concluding open directions explicitly ask whether every rational spectrahedral cone is linearly isomorphic to some closed Ramsey metric cone. Its polyhedral realization and field-descent argument motivate the new theorem.
- **Imported hypothesis:** [OpenAI family 172 catalog statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/172-classification-of-finite-euclidean/172.1-a-classification-of-finite-euclidean.md), blob `29433da7d0712d0b2778f70900a8f2b2a465bef7`.
- [Pinned upstream statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026/build/sections/01-introduction.tex#L74-L88), OpenAI Math commit `3344da59991ed94f9ba711217b29c1d760badfa6`.

Other catalog candidates examined: off-diagonal Ramsey family 170, hypercube family 171, van der Waerden family 160, cycle-clique family 189, mixed multicolor Ramsey, independent rotations, Ramsey finite cores, sharp Helly and uniform jet bounds. These are not used as assumptions in the new proofs.

Targeted public searches also found the family 172 scope note (https://github.com/openai/math/blob/main/lean/docs/172.md) and its revised-paper index (https://mathcommunity.github.io/oai-math-revised/papers/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026/). No duplicate of the new spectrahedral realization theorem was identified in that limited search. This is not a comprehensive priority review.
