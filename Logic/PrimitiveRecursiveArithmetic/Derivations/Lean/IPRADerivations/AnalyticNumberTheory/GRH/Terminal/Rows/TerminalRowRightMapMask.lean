import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSupportMinimum
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightInverseRank

/-!
# Transport row subset ranks through a right coordinate map

A retained row is mapped by the ordinary finite row combination.
A padded zero row stays zero in every dot product. Thus masking and
applying the right coordinate map give the same computed rank in
either order.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowRightMapMask

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape rowDot)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open LeanProofs.IPRA.Analysis.GaussianRationalRankKernelComparison (sameKernel rank_eq_of_same_kernel null_iff_of_row_dots)
open LeanProofs.IPRA.Analysis.GaussianRationalPivotRowBasis (row_dot_congr_of_entry)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_dot right_map_shape
  rank_right_map_le pullback)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank (identityCells rank_right_map_eq_of_right_inverse)
open TerminalRowSupportMinimum (retained retained_cases maskedRows subst_maskedRows masked_rows_shape
  masked_row_retained masked_row_omitted dot_zero_of_zero_row)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each masked row has the same pairing in either order. -/
theorem masked_right_map_dot (A T b N K mask l i : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] rowDot (maskedRows (rightMap A T b N K) b K mask) K l i ≐
      rowDot (rightMap (maskedRows A b N mask) T b N K) K l i := by
  let u := pullback T N K l
  let B := rightMap A T b N K
  let E := maskedRows B b K mask
  let F := maskedRows A b N mask
  have mapped := right_map_dot F T b N K l i hi
  refine Prf.eqTrans (t := rowDot F N u i) ?_ mapped.eqSymm
  refine .orE (retained_cases mask i) ?_ ?_
  · let Δ := (retained mask i ≐ zero) :: Γ
    have left : Δ ⊢[PRAAx] rowDot E K l i ≐ qzero :=
      dot_zero_of_zero_row (masked_row_omitted B b K mask i hi.wk Prf.hyp0)
    have right : Δ ⊢[PRAAx] rowDot F N u i ≐ qzero :=
      dot_zero_of_zero_row (masked_row_omitted A b N mask i hi.wk Prf.hyp0)
    exact left.eqTrans right.eqSymm
  · let Δ := (retained mask i ≐ one) :: Γ
    have left : Δ ⊢[PRAAx] rowDot E K l i ≐ rowDot B K l i :=
      row_dot_congr_of_entry (masked_row_retained B b K mask i hi.wk Prf.hyp0)
    have right : Δ ⊢[PRAAx] rowDot F N u i ≐ rowDot A N u i :=
      row_dot_congr_of_entry (masked_row_retained A b N mask i hi.wk Prf.hyp0)
    exact left.eqTrans ((right_map_dot A T b N K l i hi.wk).eqTrans right.eqSymm)

/-- Masking and right-mapping a rectangular table commute at the level of computed rank. -/
theorem rank_masked_right_map_eq (A T b N K mask : PTm n) :
    Γ ⊢[PRAAx] rank (maskedRows (rightMap A T b N K) b K mask) b K ≐
      rank (rightMap (maskedRows A b N mask) T b N K) b K := by
  let E := maskedRows (rightMap A T b N K) b K mask
  let F := rightMap (maskedRows A b N mask) T b N K
  have kernels : Γ ⊢[PRAAx] sameKernel E F b b K := by
    refine .allI (null_iff_of_row_dots _ _ _ _ _ (.allI (.impI ?_)))
    simp only [E, F, Syn.shift, subst_maskedRows, subst_rightMap, Syn.subst_subst, Syn.subst_var]
    let Δ := lt (var 0) (Syn.shift (Syn.shift b)) :: (Γ.map Fm.shift).map Fm.shift
    simpa only [Δ, Syn.shift, Syn.subst_subst, Syn.subst_var] using
      masked_right_map_dot (Γ := Δ) (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift T))
        (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift K))
        (Syn.shift (Syn.shift mask)) (Syn.shift (var 0 : PTm (n + 1))) (var 0) Prf.hyp0
  exact rank_eq_of_same_kernel E F b b K (masked_rows_shape _ _ _ _ (right_map_shape A T b N K))
    (right_map_shape (maskedRows A b N mask) T b N K) kernels

/-- Every fixed row subset has rank no larger after a right coordinate map. -/
theorem rank_masked_right_map_le (A T b N K mask : PTm n) (hA : Γ ⊢[PRAAx] shape A b N) :
    Γ ⊢[PRAAx] le (rank (maskedRows (rightMap A T b N K) b K mask) b K)
      (rank (maskedRows A b N mask) b N) :=
  le_congr (rank_masked_right_map_eq A T b N K mask).eqSymm (.eqRefl _)
    (rank_right_map_le (maskedRows A b N mask) T b N K (masked_rows_shape A b N mask hA))

/-- A presented right inverse preserves the computed rank of every fixed row subset. -/
theorem rank_masked_right_map_eq_of_right_inverse (A T U b N K mask : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N)
    (h : Γ ⊢[PRAAx] identityCells (rightMap T U N K N) N) :
    Γ ⊢[PRAAx] rank (maskedRows (rightMap A T b N K) b K mask) b K ≐
      rank (maskedRows A b N mask) b N :=
  (rank_masked_right_map_eq A T b N K mask).eqTrans
    (rank_right_map_eq_of_right_inverse (maskedRows A b N mask) T U b N K
      (masked_rows_shape A b N mask hA) h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowRightMapMask
