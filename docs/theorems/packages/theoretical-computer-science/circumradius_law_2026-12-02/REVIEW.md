# Review notes: "Euclidean geometry in the asymptotic spectrum of tensors"

Reviewed copy: `openai/math`, directory
`preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026`,
commit `3344da59991ed94f9ba711217b29c1d760badfa6` ("Merge pull request #6 from
openai/codex/update-11-24", 2026-11-24 16:18:47 -0800). The README labels it
"OpenAI · November 24, 2026 edition". `paper.pdf` has 86 pages; the source is
`build/main.tex` plus 23 further `.tex` files (5,585 lines in all).

Review date: 2 December 2026.

## 1. What was read, and how closely

| Portion | Files | Depth |
|---|---|---|
| Introduction | `intro.tex` | read in full |
| Part I, "The geometry of spectral prices" | `prices.tex`, `curvature.tex` (+ `crossing-appendix.tex`), `ew.tex`, `hilbert.tex` | read in full, statements and proofs; estimates not re-derived line by line |
| Part II, "When there are too few Euclidean directions" | `ports.tex`, `catalysts.tex`, `protocol.tex` (+ `probing-appendix.tex`, `two.tex`), `width.tex` (+ `compaction.tex`) | opening of `ports.tex` read; the rest outlined from headings and theorem statements |
| Part III, "Descent and contradiction" | `compressor.tex` (+ `port-graphs.tex`, `ports-appendix.tex`, `compressor-appendix.tex`), `exact.tex`, `descent.tex`, `diagonal.tex` (+ `trace-appendix.tex`) | outlined only |
| Lean development and companion papers | — | not opened |

I found no error in the portions read. That is not a certification: the
existence proof (Parts II and III, roughly 60 pages) was not checked, and it
carries the whole paper.

A static check of the source found every `\ref`/`\eqref` target defined and
no label defined twice.

## 2. What the paper claims

- **Theorem 1.1 (`thm:main`, "Euclidean prices").** Over every field, tensors
  whose indices are placed in a real Hilbert space get prices such that a
  binary wire costs the distance between its ends, and on each finite set of
  two or more sites the prices are scaled logarithms of a spectral point
  (monotone under restriction, multiplicative, additive under direct sum).
  In every such system the binary diagonal on a finite set costs the mean
  width of its convex hull, normalised so that a segment has its length; for
  three sites this is half the perimeter.
- **`thm:flats` ("Existence of spectral flats").** Spectral flats, that is,
  copies of Euclidean space with compatible spectral prices and wires priced
  by length, exist over every field in every finite dimension. This is the
  existence statement behind Theorem 1.1.

Logical structure:

```
thm:extension, joint convexity, cor:spectral-geodesic   (prices.tex)
        -> thm:crossing -> thm:geometry (CAT(0))          (curvature.tex)
        -> lem:submod, thm:flatlaw (mean width on flats)  (ew.tex)
        -> thm:hilbert (one system on a Hilbert space,
                        given flats in all dimensions)    (hilbert.tex)
thm:flats  <- Parts II and III, by contradiction
thm:main   <- thm:hilbert + thm:flats
```

Part I is a self-contained theory of "spectral spaces". Parts II and III
assume a finite prime field `F` with a largest realised flat dimension `k`,
derive "cube exclusion", and run a compression-and-diagonalisation argument
(port graphs, routing protocol, tagged-permutation gates, amortized
simulation, diagonal argument on external wires) to a contradiction.

## 3. Comments

1. **Statements that hold only under the contradiction hypothesis.**
   `ports.tex` says: "We fix F and k through the contradiction" (ending in
   the diagonal section), and allows constants to depend on both. From there
   on,
   numbered theorems (`thm:protocol`, `thm:cheaptag`, `thm:collapse`
   "Amortized simulation", the compressor statements) are consequences of a
   hypothesis that the paper goes on to refute. They read like standalone
   results, and `thm:collapse` in particular looks like a general simulation
   theorem. None of them can be cited outside the proof. I used none of them.
2. **The existence proof is non-constructive throughout.** Flats come from a
   contradiction, and the Hilbert system from ultralimits and concentration
   on high-dimensional frames. No spectral point is exhibited and no price of
   a non-diagonal tensor is computed anywhere in the paper.
3. **What is forced and what is not.** The paper proves that diagonal prices
   are forced: they are the same in every system satisfying the axioms. It
   does not say whether the prices
   of other tensors are. The note in this archive adds one more forced
   family: in any spectral-space structure on a Hilbert space with wires
   priced by distance, the largest price in a format is the weighted
   Fermat–Weber cost of the sites (Theorem 3.1 of `paper.pdf`). The proof
   uses only `thm:extension`, `thm:geometry` and nearest-point projection.
4. **The infinite form of `thm:extension` is prose.** After the proof of
   `thm:extension` a paragraph extends the theorem to arbitrary spectral
   spaces by ultralimits, with prices replacing logarithms of spectral
   values, and with brief instructions for repeated sites and zero weights.
   `cor:spectral-geodesic` and `thm:geometry` depend on it, and so does my
   Theorem 3.1. It has no number and no displayed statement.
5. **Hyperplane cuts.** For a tensor product of diagonal tensors, the mean
   width law and Crofton's formula make the Euclidean price an integral over
   hyperplanes of the logarithms of the flattening ranks across them. For
   such tensors the Euclidean system therefore gives nothing beyond the best
   flattening. Any gain must come from tensors that are not products of
   diagonals, or from additivity under direct sums. The paper does not say
   this, and it explains what the companion papers have to exploit.
6. **Formalization scope.** According to the README, the Lean development
   identifies the price of a shared bit with the normalised mean width on a
   convex Euclidean chart, assuming jointly convex diagonal prices. That is
   the flat law under hypotheses. Existence of flats, on which everything rests, is not
   described as formalized.

## 4. Suggestions

- Mark every statement in Parts II and III that depends on the standing
  hypothesis, in the statement itself (for example "Under the hypothesis of
  Section 6, ...").
- Promote the infinite form of `thm:extension` to a numbered proposition
  with a displayed statement: the space, the sites, the weights, the
  quantity `g` defined through prices, and the conclusion that all old
  prices are preserved.
- Add the Crofton remark of comment 5 after `thm:flatlaw`.
- Add worked examples: the price of the W tensor and of the 2x2 matrix
  multiplication tensor on an equilateral triangle, or at least bounds.
  Readers currently have no non-diagonal value to test their understanding.
- Formalize `thm:extension` and `thm:geometry` next. Both are short,
  self-contained, and are what downstream arguments use; they do not depend
  on Parts II and III.
- Housekeeping: `locators.tex` is empty but is `\input` by `style.tex`; the
  label `sec:prices` is attached to "Field transfer and cube exclusion" in
  `ports.tex`, while the section of `prices.tex` is `sec:spectra`;
  `lem:spectral-closure` carries a second label `lem:border-test`; `\part`
  commands for Parts II and III sit inside `ports.tex` and `compressor.tex`
  rather than in `main.tex`.

## 5. Ideas that came out of the review

- **Rectangular formats and odd orders** (worked out in `paper.pdf`): the
  Euclidean spectral points certify asymptotic rank `n^G(a,b,c)` for format
  `n^a x n^b x n^c`, with `G` the circumdiameter of the triangle with sides
  `a,b,c` in the acute case and the largest side otherwise, and they certify
  nothing more. The threshold between the two cases was already in Tomar's
  "Euclidean prices for tensors and graphs" (Hexagon 2612.00226v1,
  2 December 2026), which also proves that asymptotic rank equals the
  largest local rank `D` when the other two are `D^a, D^b` with
  `a^2 + b^2 <= 4/5`. The annulus `4/5 < a^2 + b^2 <= 1` is open.
- **Four or more parties.** The exact value of
  `E_r(w) = sup FW_w / W` is open for `r >= 4`. The note gives
  `G(three-cluster sums) <= E_r(w) <= 2 mu / Omega`. A planar numerical
  search for 5, 7 and 9 equal weights found nothing above the three-cluster
  value.
- **Explicit tensors.** The tensors attaining the Fermat–Weber price are
  generic. An explicit family with price within `o(h)` of `h FW_w(x)` on the
  extremal triangle would give explicit tensors beating all flattenings.
- **Non-flat spectral spaces.** `thm:geometry` allows any complete CAT(0)
  space. The mean width law is proved only on flats. Tomar's paper reports
  that tripod-type points beat flattening exactly when
  `sqrt(1-a) + sqrt(1-b) < 1`, a region inside `a^2 + b^2 > 1`. Whether
  non-Euclidean placements certify more than `G(a,b,c)` in the acute region
  is open.
- **Matching upper bounds.** In the balanced case the catalogue records
  `2/sqrt 3 <= alpha <= 10161/8503`. Whether `G(a,b,c)` is the true
  universal exponent in the acute region is open, and so is whether the
  largest flattening is the answer in the obtuse region.
