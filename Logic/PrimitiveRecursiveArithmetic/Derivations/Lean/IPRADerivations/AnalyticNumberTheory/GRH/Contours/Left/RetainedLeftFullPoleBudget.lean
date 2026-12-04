import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftExteriorFold850
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportRemainderBudget

/-! Pay the complete returned-root left fold on the same computed passing
mark, with the selected and exterior pieces using the same stored weights. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftFullPoleBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_same)
open GaussianRationalHorner (qadd positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPowerDifference (bounded_sum_same)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedLeftAssignedChargeMass (chargeData chargeRow actual_charge_mass_le_report)
open RetainedLeftBinMask (mask)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftComputedBinMask (radiusTable)
open RetainedLeftContourFold (queryRows weightRows)
open RetainedRightContourRootSum (perRootFold)
open RetainedLeftExteriorFoldBudget (signedBinCaps)
open RetainedLeftExteriorFold850 (computedBinTable signed_count_caps_of_report actual_exterior_fold_850)
open RetainedLeftMarkAggregate (findMark)
open RetainedLeftMaskedPoleFold (selectedFold exteriorFold signedWeightBounds actual_left_masked_pole_fold_bound
  computed_left_pole_partition)
open RetainedLeftReportRemainderBudget (report_nodes_with_remainder_at_mark)
open RetainedLeftWeightedLocalRows (actualRowBody actualRowData reportNodeCost reportRowBody reportRowData
  report_row_at weighted_left_rows_le_report)
open RetainedLeftWeightedScore (binCaps weightedChargeBody weightedChargeMass reportBudget
  reportScoreBody reportScoreData find_weighted_mark_of_bin_caps)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact finite unsplit returned-root left contour at the original
weighted mark costs 2045 units, with one additional copy for the center. -/
theorem complete_left_pole_fold_at_mark (p y h q J H R b A C E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hA : Γ ⊢[PRAAx] le one A) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one (reportLeftDivisions R J y h))
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hU : Γ ⊢[PRAAx] le one (A*heightNumerator J (reportLeftDivisions R J y h) (reportHeightDivisions R) b))
    (caps : Γ ⊢[PRAAx] signedBinCaps q J R)
    (loCap : Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R false))
    (hiCap : Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R true))
    (weights : let Q := reportHeightDivisions R
      let N := reportLeftDivisions R J y h
      let lo := computedBinTable J R false
      let hi := computedBinTable J R true
      let a := findMark (reportScoreBody mask chargeBody) (reportScoreData J H R N chargeDenominator q hi lo)
        J R N (reportBudget chargeBody J H R q)
      let U := A*heightNumerator J N Q b
      let T := weightRows p y h (A*meshDenominator N Q) (A*leftNumerator N Q a) U
      Γ ⊢[PRAAx] signedWeightBounds J H R (A*(num 8*N)) U T C E) :
    let Q := reportHeightDivisions R
    let N := reportLeftDivisions R J y h
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := findMark (reportScoreBody mask chargeBody) (reportScoreData J H R N chargeDenominator q hi lo)
      J R N (reportBudget chargeBody J H R q)
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    let W := valueRounding R
    let M := weightedChargeMass chargeBody J H q
    Γ ⊢[PRAAx] bounded (perRootFold R V T (two*U))
      (C*(succ F*(num 2045*(Q*W)*(M+M)))) (chargeDenominator*(E*W)) := by
  intro Q N lo hi a F S L U V T W M
  let P : PTm n := chargeDenominator
  let d := P*(E*W)
  let z := pairT (pairT J H) q
  let f := actualRowBody mask
  let u := actualRowData J H R F U V lo hi
  let cost := ap2 (sumF f) (two*U) u
  let mass := ap2 (sumF (chargeRow chargeBody)) (two*U) (chargeData J H R F U q)
  let inside := selectedFold mask R V T F U lo hi
  let outside := exteriorFold mask R V T F U lo hi
  let low := ap2 (sumF (reportRowBody mask false)) (succ J*Q) (reportRowData J H R N a lo)
  let high := ap2 (sumF (reportRowBody mask true)) (succ J*Q) (reportRowData J H R N a hi)
  let sCenter := reportNodeCost mask J H R N a hi zero true
  let mCenter := inst2 (weightedChargeBody chargeBody) zero z
  have hQ := RetainedHorizontalMarkedResidual.height_mesh_positive (Γ := Γ) R
  have hW : Γ ⊢[PRAAx] le one W := Common.one_le_succ _
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have d0 := positive_product _ _ hE hW
  have d1 := positive_product _ _ hP hE
  have hd := positive_product _ _ hP d0
  have mark := find_weighted_mark_of_bin_caps mask chargeBody J H R y h P q hi lo hiCap loCap
  have selected : Γ ⊢[PRAAx] bounded inside (C*cost) (E*W) :=
    actual_left_masked_pole_fold_bound mask p y h J H R N a b A lo hi C E
      hA hN hE mark.andE₂.andE₁ weights
  have exterior : Γ ⊢[PRAAx] bounded outside ((num 850*C)*mass) (P*E) :=
    actual_exterior_fold_850 p y h q J H R N a b A C E hA hN mark.andE₁ hb hq hE caps
      (signed_count_caps_of_report q J R loCap hiCap) weights
  have selectedPay : Γ ⊢[PRAAx] bounded inside (C*(P*cost)) d :=
    bounded_radius_mono _ _ _ _ _ d0 hd (le_of_eq_add (d := zero) (by dsimp only [d]; ipra_ring)) selected
  have exteriorPay : Γ ⊢[PRAAx] bounded outside (C*((num 850*W)*mass)) d :=
    bounded_radius_mono _ _ _ _ _ d1 hd (le_of_eq_add (d := zero) (by dsimp only [d]; ipra_ring)) exterior
  have rawSplit := computed_left_pole_partition p y h J R N a b A (radiusTable J R false) (radiusTable J R true) hA hN hb
  have together : Γ ⊢[PRAAx] bounded (perRootFold R V T (two*U))
      (C*(P*cost+(num 850*W)*mass)) d :=
    bound_congr rawSplit.eqSymm (by ipra_ring) (.eqRefl _)
      (bounded_sum_same _ _ _ _ d hd selectedPay exteriorPay)
  have gridSelected : Γ ⊢[PRAAx] le cost (F*(low+high)+sCenter) :=
    weighted_left_rows_le_report mask J H R N a b A lo hi hA hN hb hU mark.andE₂.andE₁
  have nativeHigh : Γ ⊢[PRAAx] lt zero (succ J*Q) := positive_product _ _ (Common.one_le_succ J) hQ
  have sAtMost : Γ ⊢[PRAAx] le sCenter high :=
    le_congr (report_row_at mask J H R N a hi zero true) (.eqRefl _)
      (sum_term_le (reportRowBody mask true) nativeHigh)
  have mAtMost : Γ ⊢[PRAAx] le mCenter M :=
    sum_term_le (weightedChargeBody chargeBody) (Common.one_le_succ J)
  have gridCharge : Γ ⊢[PRAAx] le mass ((F*Q)*(M+M)+mCenter) :=
    actual_charge_mass_le_report chargeBody J H R N b A q hA hN hb hU
  have Sfit : Γ ⊢[PRAAx] le cost (succ F*(low+high)) :=
    le_trans gridSelected (le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_left (F*(low+high)) (le_trans sAtMost (le_add_left high low))))
  have Cfit : Γ ⊢[PRAAx] le mass (succ F*(Q*(M+M))) := by
    have ctr : Γ ⊢[PRAAx] le mCenter (Q*(M+M)) :=
      le_trans (le_trans mAtMost (le_add_right M M))
        (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (M+M) hQ))
    exact le_trans gridCharge (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left ((F*Q)*(M+M)) ctr))
  have markPay : Γ ⊢[PRAAx] le (P*(low+high)+(num 850*Q*W)*(M+M)) (num 2045*(Q*W)*(M+M)) :=
    report_nodes_with_remainder_at_mark mask chargeBody J H R y h lo hi P q loCap hiCap
  have budget : Γ ⊢[PRAAx] le (P*cost+(num 850*W)*mass) (succ F*(num 2045*(Q*W)*(M+M))) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add₂ (mul_le_mul_left P Sfit) (mul_le_mul_left (num 850*W) Cfit)))
      (mul_le_mul_left (succ F) markPay)
  exact bounded_radius_mono_same hd (mul_le_mul_left C budget) together

/-- Cancel the original height mesh and value rounding. The center
factor is absorbed by the fact that the abscissa refinement is at least eight. -/
theorem cancel_left_mesh_scale (z C F Q W M P D : PTm n)
    (hF : Γ ⊢[PRAAx] le (num 8) F) (hQ : Γ ⊢[PRAAx] le one Q) (hW : Γ ⊢[PRAAx] le one W)
    (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded z (C*(succ F*(num 2045*(Q*W)*(M+M)))) (P*(((F*Q)*D)*W))) :
    Γ ⊢[PRAAx] bounded z (C*(num 2301*(M+M))) (P*D) := by
  have hF' := le_trans (Common.one_le_succ (num 7)) hF
  have hOld := positive_product P (((F*Q)*D)*W) hP
    (positive_product _ _ (positive_product _ _ (positive_product _ _ hF' hQ) hD) hW)
  have extra : Γ ⊢[PRAAx] le (num 2045) (num 256*F) :=
    le_trans (le_of_eq_add (d := num 3) (by ipra_ring)) (mul_le_mul_left (num 256) hF)
  have ratio : Γ ⊢[PRAAx] le (num 2045*succ F) (num 2301*F) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (num 2045*F) extra)
  exact bounded_radius_mono z _ _ _ _ hOld (positive_product _ _ hP hD)
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (P*D*C*(M+M)*Q*W) ratio)) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftFullPoleBudget
