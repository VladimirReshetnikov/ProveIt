# Source audit and dependencies

Accessed using the GitHub connector on December 1, 2026. The following identifies the main source files by path and Git blob SHA returned during inspection. These are blob hashes, not commit hashes.

Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

| Path (relative to docs/theorems) | Blob SHA | Use |
| --- | --- | --- |
| README.md | c82bdda14953ed5f8d4fbf996569e605891d0087 | Local research package inventory (137 packages, 965 listed statements) |
| web/README.md | 985b403abcdc6749a166aefe6a974b19fb85d911 | Web catalog structure, pinned upstream snapshots |
| web/openai/number-theory/004-hilberts-tenth-problem-over-q/004.1-hilberts-tenth-problem-over.md | fb0adc23dce21a40c9ac1868bcf17b119b508915 | Assumed rational H10 theorem and Turing degree 0′; no many-one-completeness or fixed-variable assertion |
| packages/octic_spheres_research/README.md | dd028736f938249e814ab90182b3a3c413e58c4e | Main construction scope |
| packages/octic_spheres_research/paper.tex | b9a121698e074981380cb2a898df0e52c787b905 | Sections 2–3: selector and compact quadratic witness encoding. Reproved and used directly; the smooth octic conclusion is not needed |
| packages/sparse_rational_points/paper.tex | 92f6d74c9e3d04dfc8bc0b424481950309a21ed7 | Related gate encoding and local-solubility approach; no dependence on this paper's theorem |
| packages/rational_point_universality_2/README.md | d5d338bf37ac6ce456b222af462116f27a3142fc | Related scope; no dependency |

The top-level theorem inventory and web vendor indexes (OpenAI, Anthropic, AxiomMath) were inspected, including the OpenAI numbered family index. The focused result uses the two identified sources; the collection as a whole was not proof-audited. The web catalog pins OpenAI/math at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.

Pinned upstream rational Hilbert tenth manuscript (6 Oct 2026):
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026

The modern arithmetic theorem is an assumption for Corollary 1.2 and the dependent complexity/witness-bound conclusions, following the user's instruction. The reductions themselves and the explicit counterexamples do not assume it. The unconditional marked result uses DPRM. No upstream theorem was independently verified.

## Prior art and limited novelty search

* V. A. Roman'kov, *Diophantine questions in the class of finitely generated nilpotent groups*, J. Group Theory 19 (2016), 497–514. https://doi.org/10.1515/jgth-2016-0504 . The abstract and later survey describe the already-known uniform retract undecidability for class-two nilpotent groups. The manuscript does not claim this basic result as new.
* V. A. Roman'kov, N. G. Khisamiev, A. A. Konyrkhanova, *Algebraically and verbally closed subgroups and retracts of finitely generated nilpotent groups*, Siberian Math. J. 58 (2017), 536–545. https://www.mathnet.ru/eng/smj2889 . Relevant structural results and a decision procedure for the free nilpotent case.
* Group theory open-problem background N9: https://shpilrain.ccny.cuny.edu/gworld/problems/Back2.html . Distinguishes the uniform retract problem from the fixed ambient group question. We do not resolve the latter.
* Search phrases included combinations of `rational representation nilpotent group Heisenberg quotient`, `rank two alternating matrix undecidability`, `nilpotent group retract Hilbert tenth`, and `Heisenberg quotient representation minimal dimension`. The exact combined local–global and three-versus-four statement was not located in these results; this does not establish priority.

The mathematical contribution in the manuscript is the direct cross-commutator construction, rational rank-one chart forcing, explicit rank-two upper witness, low-dimensional collapse lemma, unmarked integral quotient construction, and marked local–global specialization. Some ingredients are standard. The manuscript is not peer reviewed or machine-checked.
