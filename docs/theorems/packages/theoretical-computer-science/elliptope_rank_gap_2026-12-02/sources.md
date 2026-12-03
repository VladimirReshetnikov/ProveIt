# Source provenance

Accessed through GitHub on 2 December 2026 (main branch at time of access).

- [ProveIt theorem index](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems), README blob `c4826c82d0f16da3dd07dddd5b340ef095320d56`. Used to identify nearby packages and avoid repeating their headline results.
- [Web catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web), README blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`. Its OpenAI family index leads to family 004.
- [Family 004 theorem statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/number-theory/004-hilberts-tenth-problem-over-q/004.1-hilberts-tenth-problem-over.md). The source theorem and degree corollary are explicitly assumed. The catalog pins the source to commit `3344da59991ed94f9ba711217b29c1d760badfa6`. [Original degree corollary](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/build/sections/07-consequences.tex) explicitly distinguishes Turing from many-one completeness.
- [Orthogonal-rank package](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/local_probabilities_and_rational_rank/orthogonality/rational_orthogonal_rank.tex). Source of the three quadratic-field selector. The existing theorem concerns faithful graph orthogonal rank 3 versus 4; the present work uses a different model and lowers the gap to 2 versus 3 there.
- [Octic sphere package](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/number-theory/octic_spheres_research/paper.tex). Source of the bounded-witness scaling idea, adapted here to unit circle coordinates.

External literature checked at abstract/metadata level:
- [Shitov, How hard is the tensor rank?](https://arxiv.org/abs/1611.01559) (2016): broad universality for matrix completion and tensor rank. The generic undecidability transfer alone would not be new.
- [Chawin–Haviv, New Hardness Results for Low-Rank Matrix Completion](https://doi.org/10.4230/LIPIcs.MFCS.2025.37) (2025): NP-hardness for real PSD completion and approximation.
- [Majumdar, Affine Rank Minimization is ER Complete](https://arxiv.org/abs/2602.14037) (2026): real affine-rank feasibility. Not a proof of the present simultaneous rational-rank promises.

The paper proves its own transfer. This targeted search is not an exhaustive priority review of all papers or all 258 internal packages and web families.
