# Source and novelty audit (1 December 2026)

The three public repository READMEs were retrieved through GitHub. The OpenAI
catalogue had 730 manuscripts and 375 families. Both required OpenAI inputs
were checked in their original LaTeX introduction sections, rather than
inferred from headlines. This audit checks statements and dependencies, not the
proofs in their entirety; their correctness is assumed as requested.

## Main inputs

1. OpenAI, Goldfeld's analytic density conjecture and the 2-converse for
   elliptic curves (7 October 2026), family 006.
   https://github.com/openai/math/tree/main/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026
   - `build/sections/00-introduction.tex`, theorem `thm:main-density`,
     Git blob SHA `f4d7f4c773949bebc808ba9ebf53655d5b34ee0b`.
   - `build/sections/01-preliminaries.tex`, root-number formula and forward
     analytic-low-rank implication, blob `3d35ae38cf7c42e8c76679635f37a8e6c02a26c3`.
   - The input is density one of ranks <=1 in signed squarefree parameters;
     no rate and no thin-set assertion is required.
2. OpenAI, Exact Birch--Swinnerton-Dyer Formula from Low Selmer Corank
   (7 October 2026), family 002.
   https://github.com/openai/math/tree/main/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026
   - `build/sections/01-introduction.tex`, theorem `thm:main`,
     blob `8afa7de5ae4ade572e70565d81d624bd34476c4e`.
   - Applies to full Selmer corank 0 or 1 at some prime. The forward theorem
     and Kummer sequence establish this hypothesis for analytic rank <=1.
3. AxiomMath, The extended Riemann hypothesis for totally real fields.
   https://github.com/AxiomMath/erh-totally-real
   - README blob `45d32957cf2ea12564176713cbfa745dd514d4a5`.
   - Public conclusions used: `totallyReal_poleRemovedZeta`,
     `cm_poleRemovedZeta` and norm twists. The three external axioms are
     explicitly disclosed in that README. Used only for the optional ERH corollary.
4. Anthropic, formal-math, https://github.com/anthropics/formal-math
   - README blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`.
   - Its catalogue was inspected. No Anthropic theorem is needed; using an
     irrelevant result simply to create a three-way dependency would be misleading.

## Related work located by targeted searches

- Costa and Lozano-Robledo, *Elliptic curve rank growth in multi-quadratic
  extensions*, 22 Oct 2026, https://arxiv.org/abs/2610.31925. Gives explicit
  rank-growth lower bounds for individual curves with parity/technical hypotheses.
- Widmer, *On the Northcott property for infinite extensions*, 2023,
  https://doi.org/10.2140/ent.2023.2.1. Explains the earlier Bombieri--Zannier
  result for the maximal abelian subfield of a bounded-degree compositum.
- Milne, *On the arithmetic of abelian varieties*, 1972,
  https://doi.org/10.1007/BF01425446. Standard restriction-of-scalars BSD comparison.
- Smith, *The Birch and Swinnerton-Dyer conjecture implies Goldfeld's conjecture*,
  2025, https://arxiv.org/abs/2503.17619. Context for Selmer distribution.

The claimed contribution is the combined universal exact-rank/late-character/
BSD-defect/explicit-height theorem, not the classical rank decomposition or
Northcott property in isolation. No identical theorem was found in the limited
search, but this does not establish priority. No full proof checking of all 730
manuscripts, exhaustive literature review, or Lean kernel certification was done.
