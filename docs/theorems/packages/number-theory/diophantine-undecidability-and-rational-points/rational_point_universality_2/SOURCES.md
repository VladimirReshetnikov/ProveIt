# Sources inspected

GitHub connector used to retrieve the README files of all three requested repositories, OpenAI's catalog, and the relevant source sections. The proofs in the note use two results in OpenAI's repository as assumed inputs. The others were surveyed at README level; no Anthropic or AxiomMath theorem is required.

## OpenAI/math
- README: https://github.com/openai/math/blob/main/README.md — blob `9dc39b832c0b6d9416c18a9c8d396bcda80ce351`.
- Catalog: https://github.com/openai/math/blob/main/CONTENTS.md — blob `7d4a8770643439016a70f23a4524d0ebacc78900`. Families 004 and 242.
- H10(Q), introduction: https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/build/sections/01-introduction.tex — blob `693a8ab0c2c42e664b50992e6cf605177125a7ad`.
- H10(Q), Turing degree and quartic normal form: https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/build/sections/07-consequences.tex — blob `457cbe90ef58f2f324a9b7f2906e5eb8938f`.
- Single-fold theorem and formalization scope: https://github.com/openai/math/blob/main/lean/docs/242.md — blob `bd25e975fa489a857799fe63e10890a3de33e9a7`.
- Single-fold manuscript: https://github.com/openai/math/tree/main/preprints/Single-fold-Diophantine-representations-September-24-2026.

## Other requested repositories
- https://github.com/anthropics/formal-math/blob/main/README.md — blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`.
- https://github.com/AxiomMath/erh-totally-real/blob/main/README.md — blob `45d32957cf2ea12564176713cbfa745dd514d4a5`.

## Related work (not proof dependencies)
- B. Poonen, Existence of rational points on smooth projective varieties, J. Eur. Math. Soc. 11 (2009), 529–543. https://doi.org/10.4171/JEMS/159.
- A. Kriebel, Rational-point undecidability for smooth projective varieties over the rational numbers, 6 October 2026. https://aleckriebel.com/research/rational-point-undecidability/.

The current note concerns exact point-set realization in bounded-degree affine classes with local-lifting guarantees, including a smooth relative model with geometrically integral fibers in every characteristic. This is distinct from the projective transfer. No exhaustive priority claim is made.
