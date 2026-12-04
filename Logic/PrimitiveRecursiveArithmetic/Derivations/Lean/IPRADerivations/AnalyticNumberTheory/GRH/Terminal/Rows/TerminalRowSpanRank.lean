import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSpanPath
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence

/-!
# Rank of an accepted terminal row extension

The exact child word puts the new selected row first. The other rows
are the old selected rows in order. Acceptance of the child proves
acceptance of the parent and nonmembership of the new row in the
parent span, so the selected transpose gains one in computed rank.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSpanRank

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianScalarColumnSelection (cell_congr)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose firstRow laterRows laterRow prepend_rank)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalRowChild (child_rows_zero child_rows_succ)
open TerminalRowMinor (rowSelectionTable row_selection_at subst_rowSelectionTable)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalRowSpanExtension (rowExtensionBit row_extension_bit_cases row_extension_reflection)
open TerminalRowSpanPath (pathValid path_child)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem valid_child_parts (A N R v : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b)
    (childValid : Γ ⊢[PRAAx] pathValid A b N (succ R) (v * b + r) ≐ one) :
    Γ ⊢[PRAAx] (rowExtensionBit A (digitRows b R v) R N r ≐ one) ⋏
      (pathValid A b N R v ≐ one) := by
  let parent := pathValid A b N R v
  let extra := rowExtensionBit A (digitRows b R v) R N r
  have both : Γ ⊢[PRAAx] extra * parent ≐ one := (path_child A N R v hb hr).eqSymm.eqTrans childValid
  have bit : Γ ⊢[PRAAx] extra ≐ one := by
    refine .orE (row_extension_bit_cases A (digitRows b R v) R N r) ?_ Prf.hyp0
    have vanish : (extra ≐ zero) :: Γ ⊢[PRAAx] extra * parent ≐ zero :=
      (congrMul Prf.hyp0 (.eqRefl parent)).eqTrans (zero_mul parent)
    exact .botE _ (one_ne_zero _ (both.wk.eqSymm.eqTrans vanish))
  exact .andI bit (((congrMul bit (.eqRefl _)).eqTrans (one_mul parent)).eqSymm.eqTrans both)

/-- Every accepted child has an accepted parent. -/
theorem valid_parent_of_child (A N R v : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b)
    (childValid : Γ ⊢[PRAAx] pathValid A b N (succ R) (v * b + r) ≐ one) :
    Γ ⊢[PRAAx] pathValid A b N R v ≐ one :=
  (valid_child_parts A N R v hb hr childValid).andE₂

private theorem child_first_row (A N R v : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] firstRow (rowSelectionTable A (digitRows b (succ R) (v * b + r)) (succ R) N) (entry A r) N := by
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let b' := Syn.shift b
  let R' := Syn.shift R
  let N' := Syn.shift N
  let v' := Syn.shift v
  let r' := Syn.shift r
  let j : PTm (n + 1) := var 0
  let P := digitRows b' (succ R') (v' * b' + r')
  let Δ := lt j N' :: Γ.map Fm.shift
  have first := row_selection_at (Γ := Δ) A' P (R := succ R') (i := zero)
    (Order.lt_succ_of_le (zero_le _)) (Prf.hyp0 : Δ ⊢[PRAAx] lt j N')
  have index := child_rows_zero (Γ := Δ) R' v' (Order.shift_one_le hb).wk (Order.shift_lt hr).wk
  simpa only [Δ, P, A', b', R', N', v', r', j, Syn.shift, subst_rowSelectionTable, subst_digitRows,
    PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_succ, Foundations.MasterCertificate.subst_entry, cell]
    using first.eqTrans (recode_congr (cell_congr (.eqRefl _) index (.eqRefl _)))

private theorem child_later_rows (A N R v : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] laterRows (rowSelectionTable A (digitRows b R v) R N)
      (rowSelectionTable A (digitRows b (succ R) (v * b + r)) (succ R) N) R N := by
  refine .allI (.impI (.allI (.impI ?_)))
  let A' := Syn.shift (Syn.shift A)
  let b' := Syn.shift (Syn.shift b)
  let R' := Syn.shift (Syn.shift R)
  let N' := Syn.shift (Syn.shift N)
  let v' := Syn.shift (Syn.shift v)
  let r' := Syn.shift (Syn.shift r)
  let i : PTm (n + 1 + 1) := var 1
  let j : PTm (n + 1 + 1) := var 0
  let Δ := lt j N' :: List.map Fm.shift (lt (var 0) (Syn.shift R) :: Γ.map Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i R' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift R) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  have base : Δ ⊢[PRAAx] le one b' := (Order.shift_one_le (Order.shift_one_le hb).wk).wk
  have low : Δ ⊢[PRAAx] lt r' b' := (Order.shift_lt (Order.shift_lt hr).wk).wk
  have child := row_selection_at (Γ := Δ) A' (digitRows b' (succ R') (v' * b' + r'))
    (Order.succ_le_succ hi) hj
  have parent := row_selection_at (Γ := Δ) A' (digitRows b' R' v') hi hj
  have index := child_rows_succ R' v' base low hi
  simpa only [Δ, A', b', R', N', v', r', i, j, laterRow, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one,
    subst_rowSelectionTable, subst_digitRows, PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_succ]
    using child.eqTrans ((recode_congr (cell_congr (.eqRefl _) index (.eqRefl _))).eqTrans parent.eqSymm)

/-- The literal accepted radix child has full transpose rank if its parent does. -/
theorem path_rank_of_child (A N R v : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b)
    (parentRank : Γ ⊢[PRAAx] rank (transpose (rowSelectionTable A (digitRows b R v) R N) R N) N R ≐ R)
    (childValid : Γ ⊢[PRAAx] pathValid A b N (succ R) (v * b + r) ≐ one) :
    Γ ⊢[PRAAx] rank (transpose (rowSelectionTable A (digitRows b (succ R) (v * b + r)) (succ R) N)
      (succ R) N) N (succ R) ≐ succ R :=
  prepend_rank _ _ (entry A r) R N (child_first_row A N R v hb hr) (child_later_rows A N R v hb hr)
    parentRank ((row_extension_reflection A (digitRows b R v) R N r).iffMp
      (valid_child_parts A N R v hb hr childValid).andE₁)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSpanRank
