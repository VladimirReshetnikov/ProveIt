# Sources

**ProveIt repository, `Analysis/GeneralizedRiemannHypothesis`**,
<https://github.com/VladimirReshetnikov/ProveIt/tree/main/Analysis/GeneralizedRiemannHypothesis>,
commit `7dbfc69858fadd44560ccd086ac534d94f35d174` (2026-12-02).

| Used in `paper.tex` | Statement in the article | File | How used |
|---|---|---|---|
| definition of `M(A)`, easy half of duality | `zfg:prop:duality` | `Article/sections/zfg.tex` | definition; the half needed is reproved (Lemma 2.1) |
| lower constants `l_d`, old upper constant `1/(2(d-1))` | `zfg:cor:powers` | `zfg.tex` | quoted for comparison, not reproved |
| `sqrt 3 - 3/2` and `21/62` for squares, band profile `tau/(2(1+tau))` | `zfg:thm:squares`, `zfg:thm:longsq` | `zfg.tex` | quoted for comparison |
| perturbation argument | `zfg:lem:stable137` | `zfg.tex` | generalised and reproved (Lemma 2.2) |
| three-point measure for a pair `a < b <= 3a` | proof of `zfg:thm:shortsq`, `fil:cor:pair` | `zfg.tex`, `fil.tex` | Remark 6.2 and Check 3 only |
| equality cases of the mean-frequency bound | `fil:thm:meanbound` | `fil.tex` | Remark 6.4 only |
| the open question | `zfg:sec:open`, item "Squares" | `zfg.tex` | motivation |

The proofs of Theorems 1.1 and 1.2 use none of these as an input. They use
Hall's marriage theorem and elementary counting.

**G. Kozma, F. Oravecz, "On the gaps between zeros of trigonometric
polynomials"**, Real Anal. Exchange 28 (2002/03), 447–454. Not consulted.
Reference and description as given in the article.

What was read of the repository beyond these items is listed in
`REVIEW.md`, section 2.
