# Novelty and retirement audit: split completed scalar extension

Review pin: `250b88588f2c0baa9d32559c474f2b5b1b8dec33`.

## Verdict and precise novelty boundary

No matching proposal was found in the current proposal corpus or in the
mechanism inventories preserved there. The potentially new contribution is
an implementation and proof organization: construct the chart coefficient
ring and all coordinate maps by **tensor extension, completion, and
localization of a split map**, then identify that coefficient ring with the
existing bicommutant. The ring itself, its intended analytic meaning, and
the general principle of extending a linear map are not new discoveries.

In particular, the current source already calls `c.bicommutant` the closure
of `S[E/p]` with `p` inverted in the documentation of
`IsPeriodMatrix.exists_spanning_matrix`. Its actual definition is still a
centralizer of all `S`-linear endomorphisms preserving `Amax`, and
`exists_extendToBPlus` constructs extensions using the saturated graph of
the map. These are exactly the two constructions the proposal changes.
See [the existing closure description][existing-description] and
[the implemented bicommutant and graph construction][bicommutant].

The precise replacement is

\[
 C=S[T]/(pT-E),\qquad D=A_{\inf}\otimes_S C,
 \qquad C^+=\widehat C_p[1/p],\qquad
 B^+=\widehat D_p[1/p].
\]

The relation `E = unit * xi` identifies the completion of `D` with the
already defined `Amax`. The existing coordinate at `oneIndex` is an
`S`-linear retraction `q:Ainf -> S`. Tensoring, completing and localizing
`q` preserves the retraction identity. Thus `C+` embeds in `B+`, and every
coordinate has `C+` as its actual codomain. This avoids any appeal to a
general faithfully flat descent theorem, any proof that completion is
exact on arbitrary injections, and any new restricted-product basis
theorem. Completeness is used **before** inverting `p`; the `(p)`-adic
completion of `B+` itself would be the wrong object.

## Search scope and closest prior work

The targeted search covered all **141** inventoried prose, TeX and tabular
evidence files in the **16** current proposal directories. It was then
extended to the remaining **197** non-PDF text files, including Lean,
Python, shell, JSON manifests and patches: **338 text files in total**.
`completion_novelty_search.json` records the queries and every match.

The 141-file search has no occurrences of `bicommutant`, double
centralizer/commutant, graph-and-saturation within the searched context,
or tensor-and-completion within the searched context. The supplementary
scan finds six bicommutant occurrences, all source-path/module-name
metadata in four JSON manifests. None describes a replacement. The
`S_B` occurrences in the quadratic-descent report denote a different
matrix expression. The split-tensor occurrences in the Weyl-duality
report describe the existing ambient tensor embedding for Weyl rows,
not a completed coefficient ring. Other completion/scalar proximity
matches concern rank completion, coefficient cost accounting, or the
completion status of a proposal.

The closest substantive prior review is the Kummer proposal's
[background discussion of Kisin frames][kummer-background]. It observes
that `PeriodMatrixBasis.lean` already uses elementary coefficient
descent and warns that saying “faithfully flat descent” does not establish
the hypotheses or the integral denominator estimates. The present
proposal respects that boundary: it changes the scalar-ring construction
and extension functor while retaining the module descent and denominator
arguments. The Kummer [main report][kummer-report] also explicitly rejects
replacing the Kisin theorem by a stronger named comparison theorem.

The [weighted-cover exclusion review][weighted-review] lists Kisin and
comparison support as residual search areas, but explicitly calls this a
research direction rather than a proved simplification. It contains no
split completed scalar-extension construction. The preserved
[56-package historical mechanism inventory][historical-inventory] covers
unramified Frobenius precision profiles and possible crystalline colength
reuse; those concern arithmetic estimates rather than this scalar-ring
interface. Historical entries not available as current primary reports
were checked through that inventory, with its original review-depth
caveats preserved. This is a corpus-specific novelty assessment, not a
claim of priority in the mathematical literature.

## Exactly what can be retired or rewritten

The following counts concern the pinned `Bicommutant.lean`. A physical
span begins at the declaration and ends with its proof, excluding its
preceding documentation. A code line contains non-comment,
non-whitespace text after masking Lean line comments and nested block
comments. `completion_retirement_counts.json` records the ranges and
counts. A changed declaration still needs a replacement; these numbers
are **gross affected source**, not achieved or predicted net savings.

| Existing component | Physical lines | Code lines | Proposed treatment |
|---|---:|---:|---|
| `exists_extendToBPlus` | 74 | 63 | Retire the saturated-graph construction; use tensor/completion/localization of `f`. |
| `smul_extendToBPlus_mem_bicommutant` | 26 | 22 | Retire the general double-density commutator argument. Its only internal consumers are coordinate membership and Frobenius stability. |
| Bicommutant definition, membership characterization, inclusion of `S` | 9 | 9 | Replace the primary definition by the scalar image; retain a compatibility theorem if useful. |
| Chosen extension, its two specifications, scalar linearity and coordinate definition | 13 | 12 | Rework as typed functorial maps and their computation rules. |
| Coordinate membership and `oneIndex` fixed-point theorem | 16 | 14 | Replace by codomain typing and the preserved retraction identity. |
| Fraction saturation and inverse of `p` | 14 | 12 | Use retraction cancellation and localization. |
| Frobenius stability and inverse of `phi(E)` | 19 | 14 | Use the induced endomorphism of the explicit scalar ring; retain the necessary unit calculation. |
| **Total affected** | **171** | **146** | Charge all new ring constructions, equivalences, completion maps and compatibility proofs against this budget. |

Only the first two rows are substantial implementations directly retired:
**100 physical / 85 code lines**. The remaining **71 / 61** lines are
existing interface declarations whose replacements may be shorter,
similar in length, or longer. No measurement of net saving is possible
without an integrated port.

There are two small external uses of the raw centralizer presentation:
the inclusion of `Qp` in `FixedRatios.lean`, and the proof that a Galois
element fixing `S` fixes the entries of `Z` in `PeriodMatrixFrame.lean`.
They become scalar-algebra and functoriality consequences; their
enclosing theorems remain. See [the first consumer][fixed-ratios] and
[the second consumer][period-frame]. These fragments are not added to
the gross count above.

The finite-coordinate approximation theorem, the scalar decompositions,
the divisibility by `z` arguments, and the integral descent in
`PeriodMatrixBasis.lean` remain mathematical obligations. The current
generic contraction theorem already packages bounded Frobenius
predecessors and the essential `xi`-saturation step; a valuation slogan
or Neumann-series name does not remove that work. Likewise,
`RadiusLemma.extendedCoord_oneIndex_ev` allows an arbitrary formal-series
algebra map; its continuity is not an automatic consequence of choosing
an explicit completed scalar ring.

The defensible claim is therefore a substantial local simplification of
the construction and its explanation, with a smaller and more natural
public interface. It is not evidence for shortening the whole RH/GRH
development by a large fraction, deleting Kisin descent, or eliminating
the local arithmetic estimates.

[existing-description]: https://github.com/VladimirReshetnikov/ProveIt/blob/250b88588f2c0baa9d32559c474f2b5b1b8dec33/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean#L470-L475
[bicommutant]: https://github.com/VladimirReshetnikov/ProveIt/blob/250b88588f2c0baa9d32559c474f2b5b1b8dec33/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/Lib/PadicHodge/Kisin/Bicommutant.lean#L84-L179
[kummer-background]: https://github.com/VladimirReshetnikov/ProveIt/blob/250b88588f2c0baa9d32559c474f2b5b1b8dec33/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_kummer_simplification/audit/background_review.txt#L74-L100
[kummer-report]: https://github.com/VladimirReshetnikov/ProveIt/blob/250b88588f2c0baa9d32559c474f2b5b1b8dec33/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_kummer_simplification/report.tex#L512-L518
[weighted-review]: https://github.com/VladimirReshetnikov/ProveIt/blob/250b88588f2c0baa9d32559c474f2b5b1b8dec33/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_weighted_cover_review/grh_weighted_cover/evidence/proposal_audit.md#L240-L246
[historical-inventory]: https://github.com/VladimirReshetnikov/ProveIt/blob/250b88588f2c0baa9d32559c474f2b5b1b8dec33/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification/audit/novelty_summary.tsv
[fixed-ratios]: https://github.com/VladimirReshetnikov/ProveIt/blob/250b88588f2c0baa9d32559c474f2b5b1b8dec33/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/Lib/PadicHodge/Crystalline/FixedRatios.lean#L174-L181
[period-frame]: https://github.com/VladimirReshetnikov/ProveIt/blob/250b88588f2c0baa9d32559c474f2b5b1b8dec33/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean#L402-L418
