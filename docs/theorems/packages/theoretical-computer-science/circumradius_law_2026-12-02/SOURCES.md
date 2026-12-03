# Sources

## Used as assumptions

**OpenAI, "Euclidean geometry in the asymptotic spectrum of tensors"**,
"November 24, 2026 edition".
<https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026>,
commit `3344da59991ed94f9ba711217b29c1d760badfa6` (2026-11-24). Catalogued in
ProveIt as OpenAI family 379.1.

| Input in `paper.tex` | Statement in the preprint | File |
|---|---|---|
| E | `thm:main` "Euclidean prices", `thm:hilbert` "Isometry-invariant spectral prices" | `intro.tex`, `hilbert.tex` |
| X | `thm:extension` "Exact extension", part (2), in the form for arbitrary spectral spaces given in the paragraph after its proof | `prices.tex` |
| C | `cor:spectral-geodesic` "Geodesic extension", `thm:geometry` "Curvature" | `prices.tex`, `curvature.tex` |
| Z | `lem:spectral-closure` "Closure at a fixed placement" | `prices.tex` |
| (Prop. 3.2, border rank over the algebraic closure) | `lem:comparison` | `prices.tex` |

Part I was read in full. Parts II and III (the proof of `thm:flats`) were
not verified; see `REVIEW.md`.

## Used for context and comparison

**ProveIt theorem catalog**,
<https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems>,
commit `953ad878a88a2692407d0935d6203556f6f15653`, accessed 2 December 2026.

- `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/`
  (379.1, 379.4, 379.6 and `lean.md`): the statement that the exponent of
  matrix multiplication is 9/4, and the rectangular exponent formula
  `omega(x,y,z) = x + y + max(0, (x+y)z - xy)^2 / (4xyz)` for `x >= y >= z`,
  used only in Remark 6.2 and Check 8.
- `web/hexagon_complexity_catalog.tex`, entries C20 and R02: the bounds
  `2/sqrt 3 <= alpha <= 10161/8503` for balanced order-three tensors, and
  the upper bound `m + O(m^(-1/3))` for odd orders, used only in the
  introduction and in Remarks 6.1 and 6.3.

- `web/hexagon_complexity_catalog.tex`, entry R03: asymptotic rank exactly
  `D` for local ranks `D, D^a, D^b` with `a^2 + b^2 <= 4/5`.

**J. Alman, M. Michałek, V. Vassilevska Williams, "Upper and lower bounds
for the universal asymptotic rank exponent"**, Hexagon deposit
`2611.01211v1`. Abstract page only. Not verified.

**T. S. Tomar, "Euclidean prices for tensors and graphs"**, Hexagon deposit
`2612.00226v1`, 2 December 2026, 42 pages,
<https://hexagonmath.org/2612.00226v1>. Read through an automated text
extraction of the PDF (first 100,000 of about 146,000 characters queried in
detail). Overlapping content, as reported by the extraction: Proposition 1.1
(generic failure for `a^2 + b^2 > 1` over infinite fields), Lemma 3.4 (star
bound attained at Euclidean points; same argument as Theorem 3.1 here),
Lemmas 4.1, 4.2 (`FW <= W` inside the unit disc), Lemma 7.1 (a triangle
with `FW > W` outside it), Section 7.3 (tripod criterion). Not verified.

**Y. Liu, "A uniform exponent bound for asymptotic tensor rank"**, Hexagon
deposit `2611.00972v1`, 24 November 2026,
<https://hexagonmath.org/2611.00972v1>. Abstract page only. Not verified.

## Classical references

- V. Strassen, "The asymptotic spectrum of tensors", J. reine angew. Math.
  384 (1988): spectral points, and asymptotic rank as their maximum.
- V. Strassen, "Algebra and complexity", First European Congress of
  Mathematics, Vol. II, Birkhäuser 1994: the asymptotic rank conjecture.
- M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*,
  Springer 1999, Proposition II.2.4: nearest-point projection onto a
  complete convex subset of a CAT(0) space is 1-Lipschitz.
- P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity
  Theory*, Springer 1997, Chapter 14: rank and multiplicative complexity.

Bibliographic details of the classical references are given from memory.
