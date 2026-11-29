# Late proposal addendum: finite sampling and direct CM symbols

**Verdict:** the newly added dossier does not duplicate the proposed split
tensor–completion construction of the Kisin scalar ring. The nonduplication
assessment remains unchanged after this candidate-specific review.

## Pins and verification

The mathematical source review, source manifest, line counts and import
path remain pinned to
`250b88588f2c0baa9d32559c474f2b5b1b8dec33`.
This addendum separately checks the new seventeenth proposal dossier at
`5de4aafaf8fc5d50e4050a970dee52284c41c8ba`, three commits later.
It does not silently update any source count or claim a new whole-project
build. The [pinned comparison][compare] and `late_head_check.json` record
the intervening changes. None of those changes modifies the Kisin
`Bicommutant.lean` target or the source files in the recorded import-path
witness.

The new dossier is
[`grh_simplification_review/grh_simplification`][dossier], titled
**Finite sampling and direct CM symbols**. Its own mathematical review
uses the older source pin `9f4baafefb9e7b63eddc520f55747daf0ed20623`;
that internal pin is distinct from both pins above.

All **33 fetched text files** were checked against the expected Git blob
SHA-1 identities in `late_head_check.json` using

`SHA1(b"blob " + decimal_byte_length + b"\0" + raw_file_bytes)`.

The result is **33 matches, zero mismatches, zero missing text files**.
The comparison also lists **one added PDF**, `report.pdf`, which was not
fetched for this late text-only review. Its expected identity is recorded
separately in `late_proposal_verification.json`. Thus the late dossier has
34 added files in the comparison, of which 33 text files were verified.
This late PDF omission is separate from the three PDF omissions recorded
in the original source manifest.

## Mechanisms inspected and their boundaries

I read the README, main report, all six included TeX sections, and all five
notes concerning the mathematics, source adapters, independent reviews
and novelty boundaries. The targeted keyword search covered all 33 text
files, including supporting Lean and JSON files. I did not rerun the
dossier's Lean checks or independently certify its source integration.

| Mechanism in the late dossier | Exact proposed change | Relation to split completion |
|---|---|---|
| Finite Schur sampling for theta norm balls | A finite rank-one reconstruction identity determines an invariant ultrametric norm up to scale. A maximal determinant minor gives a Gauss basis, finite-free balls at attained radii, and a reduction-rank interface. The smaller first port uses finite reconstruction alone. | The consumer is `Lib/Shimura/ThetaNormality/NormalGeneration.lean`. This uses finite sample linear algebra, with no completed coefficient ring, extension of `Ainf` maps, or centralizer identification. |
| Direct finite-idele CM symbol | Evaluate the splitting character on finite real-subfield ideles by the quadratic Artin sign, using the retained sign-refined norm decomposition and principal-idele phase formula. Recover the local value `-1` without the full-idele norm-kernel construction. | The consumer is `Lib/ClassField/Global/CMSplittingCharacters.lean`. Its field-theoretic character restriction is separate from the Kisin scalar-ring and coordinate-map construction. |
| Prefix-head height moments | Inject heads into their tuple of prefix products, majorize nonnegative coordinate weights by an existing inverse-cubic height moment, enlarge to a Cartesian product and factor the finite sum. | The consumer is `New/Spanning/MainTerm/GlobalSieve.lean`. This is a summation interface and has no scalar-completion step. The dossier itself calls it a secondary refactor. |

The primary arguments and source boundaries appear in the
[finite-sampling section][sampling], [CM-symbol section][cm],
[height-moment section][height], and [integration section][integration].

The late [novelty note][novelty] mentions having examined
consumer-specific Kisin comparison, but explicitly says it established
no concrete additional deletion with replacement obligations discharged.
That is a record of a rejected research direction, not a proposal for
constructing `S[T]/(pT-E)`, extending a split coordinate by tensoring and
completion, or replacing the saturated-graph and double-commutator
arguments. Occurrences of `Kisin` and `Bicommutant` elsewhere in the late
dossier are historical source-freshness metadata. The targeted search
found no split completed-scalar construction.

## Consequence for the current recommendation

Retain the precise novelty claim already stated in the main review:
construct

\[
C=S[T]/(pT-E),\qquad D=A_{\inf}\otimes_S C,
\qquad C^+=\widehat C_p[1/p],
\]

and transport the existing split coordinate `Ainf -> S` through tensor
extension, completion and localization. This supplies typed scalar-valued
coordinates and identifies their scalar image with the existing
bicommutant. The current source's identification of its intended ring
with the closure of `S[E/p]` was already credited; no claim of discovering
that ring is added here.

The late dossier's three mechanisms should be added to the excluded
proposal catalogue. They do not alter the current proposal, its measured
gross replacement surface, or the requirement to charge all new adapters
before claiming net Lean-line savings. This is a targeted comparison
against one new dossier, not a renewed audit of the whole historical
corpus or a literature-priority claim.

[compare]: https://github.com/VladimirReshetnikov/ProveIt/compare/250b88588f2c0baa9d32559c474f2b5b1b8dec33...5de4aafaf8fc5d50e4050a970dee52284c41c8ba
[dossier]: https://github.com/VladimirReshetnikov/ProveIt/tree/5de4aafaf8fc5d50e4050a970dee52284c41c8ba/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification_review/grh_simplification
[sampling]: https://github.com/VladimirReshetnikov/ProveIt/blob/5de4aafaf8fc5d50e4050a970dee52284c41c8ba/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification_review/grh_simplification/sections/finite_sampling.tex
[cm]: https://github.com/VladimirReshetnikov/ProveIt/blob/5de4aafaf8fc5d50e4050a970dee52284c41c8ba/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification_review/grh_simplification/sections/cm_symbol.tex
[height]: https://github.com/VladimirReshetnikov/ProveIt/blob/5de4aafaf8fc5d50e4050a970dee52284c41c8ba/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification_review/grh_simplification/sections/height_moments.tex
[integration]: https://github.com/VladimirReshetnikov/ProveIt/blob/5de4aafaf8fc5d50e4050a970dee52284c41c8ba/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification_review/grh_simplification/sections/integration.tex
[novelty]: https://github.com/VladimirReshetnikov/ProveIt/blob/5de4aafaf8fc5d50e4050a970dee52284c41c8ba/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification_review/grh_simplification/notes/novelty_boundaries.md
