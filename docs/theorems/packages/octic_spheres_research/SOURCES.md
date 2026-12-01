# Sources inspected and version identifiers

Accessed via the GitHub connector on December 1, 2026, ref `main` of `VladimirReshetnikov/ProveIt`. The following are Git blob identifiers (not commit IDs). The catalog's snapshot is December 1, 2026.

| Path relative to repository root | Git blob SHA |
|---|---|
| `docs/theorems/README.md` | `122d41fe30a3aa1b6d0f9aa46876fa9b9c0c2f27` |
| `docs/theorems/RESULTS.md` | `d4b9ee75508c1c8f9b0307a7cb01c17fee8cc502` |
| `docs/theorems/web/README.md` | `985b403abcdc6749a166aefe6a974b19fb85d911` |
| `docs/theorems/packages/algebraic_spheres_degree12/paper.tex` | `42579c6fef8f905c1ccef6b7fa02b8027b5a602d` |
| `docs/theorems/packages/ai_math_research_extensions_2026-12-01/geometry/near_round_undecidability.tex` | `0259ec523984104dc11475c8d0f3130f1165f971` |
| `docs/theorems/packages/rational_point_universality/paper.tex` | `4f38854566ff37f6c958e26e7f33bd7251a19d2e` |
| `docs/theorems/web/openai/number-theory/004-hilberts-tenth-problem-over-q/README.md` | `e5993c80b910b8805a136f6d7ef2468bd32c3a69` |
| `docs/theorems/web/openai/number-theory/004-hilberts-tenth-problem-over-q/004.1-hilberts-tenth-problem-over.md` | `fb0adc23dce21a40c9ac1868bcf17b119b508915` |

The package and web vendor/family indexes were surveyed, rather than every manuscript in the collection individually. The relevant theorem statements from the other packages on rational point universality, smooth local-global reductions, elliptic lifting, and sparse rational points were inspected in RESULTS.md. The three principal package constructions were read in their LaTeX sources. No independent Lean verification of upstream theorems was performed. The catalog expressly records that the package results are not yet checked or formalized by ProveIt.

The arithmetic assumption is OpenAI family 004.1, Theorem `thm:main` and Corollary `thm:degree-normal-form`, pinned by the web catalog to OpenAI commit `3344da59991ed94f9ba711217b29c1d760badfa6`:
- https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/build/sections/01-introduction.tex
- https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/build/sections/07-consequences.tex

The stronger, optional fixed-dimension remark uses the additional Diophantine definability premise explicitly described by the degree-twelve sphere package. It is not an implication asserted solely from the Turing-degree result in family 004.1.

Limited public prior-art search: Poonen (2009), https://doi.org/10.4171/JEMS/159 ; Kriebel (2026), https://aleckriebel.com/research/rational-point-undecidability/ . Neither general projective undecidability nor the individual arithmetic and radial gates are claimed as novel. No claim of priority against the entire mathematical literature is made.
