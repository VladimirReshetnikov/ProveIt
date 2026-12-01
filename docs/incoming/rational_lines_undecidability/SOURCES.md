# Source audit

Repositories surveyed by GitHub connector:

- https://github.com/openai/math (README blob `9dc39b832c0b6d9416c18a9c8d396bcda80ce351`)
- https://github.com/anthropics/formal-math (README blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`)
- https://github.com/AxiomMath/erh-totally-real (README blob `45d32957cf2ea12564176713cbfa745dd514d4a5`)

The sole recent theorem imported is OpenAI family 004, *Hilbert's tenth problem over the rational numbers*, October 6, 2026. Two source files read via GitHub:

1. `preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/build/sections/01-introduction.tex` — blob `693a8ab0c2c42e664b50992e6cf605177125a7ad`. Main theorem: no decision procedure for rational zeros of integral polynomials with variable count part of input.
2. `preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/build/sections/07-consequences.tex` — blob `457cbe90ef58f2f324f334a9b7f2906e5eb8938f`. Turing degree 0', quartic normal form; the source expressly does not establish many-one completeness or an existential definition of Z in Q.

Both paths are relative to https://github.com/openai/math/blob/main/. The observed blob IDs are content identifiers, not commit identifiers. The upstream arithmetic proof was not audited or rebuilt, since its correctness is assumed in the task.

Published transfer: Bjorn Poonen, *Existence of rational points on smooth projective varieties*, J. Eur. Math. Soc. 11 (2009), 529–543, https://doi.org/10.4171/JEMS/159. Effective reduction of arbitrary rational-point existence to the problem for smooth projective geometrically integral varieties over a number field.

Related recent work, context only:

- Alec Kriebel, *Rational-point undecidability for smooth projective varieties over the rational numbers*, Oct. 6, 2026, https://aleckriebel.com/research/rational-point-undecidability/ . This is not a claim of novelty for projective rational-point undecidability itself.
- Tim Browning, Stephanie Chan, Nick Rome, *Rational lines on pairs of quadrics and cubic hypersurfaces*, Nov. 13, 2026, https://arxiv.org/abs/2611.17764 . Different geometric hypotheses, projective rational lines and local–global results.

The elementary Veronese encoding, quartic local direction gadgets, line and polynomial map degree proofs, and elliptic descent are supplied in the paper. The other two surveyed repositories are not needed for the chosen deduction. No claim of independent proof of any upstream result or exhaustive literature priority search is made.
