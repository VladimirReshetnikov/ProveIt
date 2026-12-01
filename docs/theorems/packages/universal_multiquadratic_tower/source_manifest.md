# Source manifest and dependency audit

Repositories consulted using GitHub:

- https://github.com/anthropics/formal-math — README blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`. No theorem required from this repository.
- https://github.com/openai/math — README blob `9dc39b832c0b6d9416c18a9c8d396bcda80ce351`, CONTENTS blob `7d4a8770643439016a70f23a4524d0ebacc78900`.
- https://github.com/AxiomMath/erh-totally-real — README blob `45d32957cf2ea12564176713cbfa745dd514d4a5`. The declared zero-free statements are used only for the final analytic-number-theory corollary; their external axioms are accepted as instructed.

## Exact OpenAI Math inputs

1. https://github.com/openai/math/blob/main/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/00-introduction.tex — blob `f4d7f4c773949bebc808ba9ebf53655d5b34ee0b`; theorem label `thm:main-density`. The count is on signed squarefree parameters by absolute value. Only density one for low common rank and finite Sha is needed. No quantitative rate or uniformity is assumed.
2. https://github.com/openai/math/blob/main/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/01-introduction.tex — blob `8afa7de5ae4ade572e70565d81d624bd34476c4e`; theorem label `thm:main`. The full q-power Selmer corank hypothesis is verified via the Kummer exact sequence with finite Sha, not inferred merely from a low algebraic rank. Its exact formula is accepted under the user's premise.

## Classical ingredients

- Local square classes of Q_p, CRT, squarefree density, Kummer theory.
- Cowland Kellock and Dokchitser, *Root numbers and parity phenomena* (2023), Lemma 2.10 and Theorem 2.13, https://doi.org/10.1112/blms.12931 — global root-number identity and local sign dependence. Proof of the sign-flipping assertion reproduced independently in the manuscript.
- Artin formalism for rational quadratic twists and the Mordell-Weil character decomposition; standard height and discriminant facts, canonical height theory.
- J. S. Milne, *On the arithmetic of abelian varieties*, Invent. Math. 17 (1972), 177–190, https://jmilne.org/math/articles/1972a.html — BSD under Weil restriction; classical isogeny invariance (Milne, Arithmetic Duality Theorems I.7).
- Gross–Zagier, Kolyvagin, modularity — classical analytic low-rank implication, used for the effective-search corollary.

## Related literature and limitation

Costa and Lozano-Robledo, *Elliptic curve rank growth in multi-quadratic extensions*, https://arxiv.org/abs/2610.31925 (v2, November 4, 2026). Its abstract concerns lower bounds in fixed-curve constructions under parity or additional hypotheses. The universal exact-growth theorem presented here is a candidate new synthesis, not a certified priority claim. No exhaustive literature survey or upstream proof audit was performed.
