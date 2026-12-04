import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftAssignedChargeMass
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftCommonCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.PrincipalPoleContourGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourAppendPoint

/-! The principal regularizing pole on the actual refined left edge. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalLeftCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalFubini (columnBody column_entry)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalLowerBounds (lower inverse_bound lower_congr)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (reciprocal bounded_product bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open PrincipalPoleContourGuards (pole pole_real_clearance)
open RetainedContourAppendPoint (appendPoint subst_appendPoint append_point_last)
open RetainedHorizontalMarkedResidual (height_mesh_positive)
open RetainedHorizontalReturnedCost (sum_cost_bound)
open RetainedLeftAssignedChargeMass
  (assignedCharge chargeData chargeRow charge_row_at subst_chargeData actual_charge_mass_le_report)
open RetainedLeftCommonCharge (chargeBody chargeDenominator charge_body_at charge_pays_one)
open RetainedLeftContourFold (queryRows weightRows query_lookup subst_queryRows subst_weightRows)
open RetainedLeftExteriorFoldBudget (assignedBinIndex)
open RetainedLeftMaskedPoleFold (signedWeightBounds)
open RetainedLeftReportCostAggregation (subst_meshDenominator subst_leftNumerator subst_heightNumerator)
open RetainedLeftWeightedLocalRows (assignedBinWeight)
open RetainedLeftWeightedScore (weightedChargeBody weightedChargeMass)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedRightContourRootSum (rootContribution rootCell foldData cell_at subst_foldData)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedVerticalContourClearance (factor_real_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem correction_cell (J S L U Q T j w C E : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (two*U)) (hS : Γ ⊢[PRAAx] le one S)
    (hL : Γ ⊢[PRAAx] le (two*L) S) (hE : Γ ⊢[PRAAx] le one E)
    (weight : Γ ⊢[PRAAx] bounded (entry T j) (C*w) E)
    (charge : Γ ⊢[PRAAx] le chargeDenominator Q) :
    Γ ⊢[PRAAx] bounded (qmul (entry T j) (reciprocal (qsub (entry (queryRows J S L U) j) (pole J))))
      ((two*C)*(w*Q)) (chargeDenominator*E) := by
  let P : PTm n := chargeDenominator
  let g := qsub (entry (queryRows J S L U) j) (pole J)
  have low : Γ ⊢[PRAAx] lower g one two :=
    lower_congr (qsub_congr (query_lookup J S L U j hj).eqSymm (.eqRefl _)) (.eqRefl _) (.eqRefl _)
      (factor_real_lower J L S j U (pole J) one two hS Common.one_le_two
        (pole_real_clearance J L S two hL (le_refl two)))
  have length := inverse_bound g one two (le_refl one) Common.one_le_two low
  have product := bounded_product _ _ _ _ _ _ hE (le_refl one) weight length
  have pay : Γ ⊢[PRAAx] le (((C*w)*two)*(P*E)) (((two*C)*(w*Q))*(E*one)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (two*C*w*E) charge)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hE (le_refl one))
    (positive_product _ _ (Common.one_le_succ (num 15)) hE) pay product

/-- Bound one complete correction column on the refined left mesh by
the same charged bin weights as the returned roots. -/
theorem fixed_pole_left_fold_bound (p y h q J H R N a b A C D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hU : Γ ⊢[PRAAx] le one (A*heightNumerator J N (reportHeightDivisions R) b))
    (hD : Γ ⊢[PRAAx] le one D)
    (weights : let Q := reportHeightDivisions R
      let S := A*meshDenominator N Q
      let U := A*heightNumerator J N Q b
      let T := weightRows p y h S (A*leftNumerator N Q a) U
      Γ ⊢[PRAAx] signedWeightBounds J H R (A*(num 8*N)) U T C (S*D)) :
    let Q := reportHeightDivisions R
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    let W := weightedChargeMass chargeBody J H q
    Γ ⊢[PRAAx] bounded (rootContribution (appendPoint R (pole J)) V T (two*U) (length R))
      (C*(num 3*(W+W))) (chargeDenominator*D) := by
  intro Q S L U V T W
  let F := A*(num 8*N)
  let P : PTm n := chargeDenominator
  let E := S*D
  let R' := appendPoint R (pole J)
  let body := columnBody rootCell
  let X := pairT (length R) (foldData R' V T)
  let Z := chargeData J H R F U q
  let c := inst2 (weightedChargeBody chargeBody) zero (pairT (pairT J H) q)
  have hQ : Γ ⊢[PRAAx] le one Q := height_mesh_positive R
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ hA
    (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hQ)
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have hE := positive_product _ _ hS hD
  have hL : Γ ⊢[PRAAx] le (two*L) S := by
    have cap : Γ ⊢[PRAAx] le (two*A*Q*(two*N+a)) (num 8*A*Q*N) :=
      le_trans (mul_le_mul_left (two*A*Q) (add_le_add_left (two*N) ha))
        (le_of_eq_add (d := two*A*Q*N) (by ipra_ring))
    exact le_congr (by dsimp only [L,leftNumerator]; ipra_ring)
      (by dsimp only [S,meshDenominator]; ipra_ring) cap
  have full : Γ ⊢[PRAAx] bounded (rootContribution R' V T (two*U) (length R))
      ((two*C)*ap2 (sumF (chargeRow chargeBody)) (two*U) Z) (P*E) := by
    refine sum_cost_bound body (chargeRow chargeBody) (two*U) X Z (two*C) (P*E)
      (positive_product _ _ hP hE) (.allI (.impI ?_))
    let sh (v : PTm n) := Syn.shift v
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh (two*U)) :: Γ.map Fm.shift
    let Q' := reportHeightDivisions (sh R)
    let F' := sh A*(num 8*sh N)
    let S' := sh A*meshDenominator (sh N) Q'
    let L' := sh A*leftNumerator (sh N) Q' (sh a)
    let U' := sh A*heightNumerator (sh J) (sh N) Q' (sh b)
    let V' := queryRows (sh J) S' L' U'
    let T' := weightRows (sh p) (sh y) (sh h) S' L' U'
    let R'' := appendPoint (sh R) (pole (sh J))
    let w := assignedBinWeight (sh J) (sh H) (sh R) F' U' j
    let idx := assignedBinIndex (sh R) F' U' j
    let Qc := inst2 chargeBody idx (sh q)
    have live : Δ ⊢[PRAAx] lt j (sh (two*U)) := .hyp0
    have hj : Δ ⊢[PRAAx] lt j (two*U') := by
      simpa only [Δ,sh,Syn.shift,U,U',Q,Q',PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,
        subst_heightNumerator,subst_reportHeightDivisions] using live
    have left : Δ ⊢[PRAAx] le (two*L') S' := by
      simpa only [Δ,sh,Syn.shift,L,L',S,S',Q,Q',PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,
        subst_leftNumerator,subst_meshDenominator,subst_reportHeightDivisions] using (Order.shift_le hL).wk
    have pos : Δ ⊢[PRAAx] le one S' := by
      simpa only [Δ,sh,Syn.shift,S,S',Q,Q',PTm.subst_mul,subst_meshDenominator,
        subst_reportHeightDivisions] using (Order.shift_one_le hS).wk
    have book : Δ ⊢[PRAAx] bounded (entry T' j) (sh C*w) (S'*sh D) := by
      simpa only [Δ,sh,Syn.shift,T,T',w,F,F',S,S',L,L',U,U',Q,Q',PTm.subst_mul,PTm.subst_num,
        subst_weightRows,subst_entry,subst_meshDenominator,subst_leftNumerator,subst_heightNumerator,
        subst_reportHeightDivisions] using weights.allOpen.wk.impE live
    have paid : Δ ⊢[PRAAx] le chargeDenominator Qc :=
      le_congr (.eqRefl _) (charge_body_at (sh q) idx).eqSymm
        (charge_pays_one (sh q) idx (Order.shift_one_le hq).wk)
    have row := correction_cell (sh J) S' L' U' Qc T' j w (sh C) (S'*sh D)
      hj pos left (positive_product _ _ pos (Order.shift_one_le hD).wk) book paid
    have query := (column_entry (Γ := Δ) rootCell j (length (sh R)) (foldData R'' V' T')).eqTrans
      (cell_at R'' V' T' j (length (sh R)))
    have recip : Δ ⊢[PRAAx]
        reciprocal (qsub (entry V' j) (entry R'' (length (sh R)))) ≐
          reciprocal (qsub (entry V' j) (pole (sh J))) := by
      ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2)
        with [.eqRefl _,append_point_last (sh R) (pole (sh J))]
    have ex := query.eqTrans (qmul_congr (.eqRefl _) recip)
    have read := charge_row_at (Γ := Δ) chargeBody (sh J) (sh H) (sh R) F' U' (sh q) j
    simpa only [Δ,sh,j,body,Syn.shift,X,Z,R',R'',V,V',T,T',S,S',L,L',U,U',F,F',Q,Q',P,E,
      subst_pairT,subst_chargeData,subst_foldData,subst_appendPoint,PrincipalPoleContourGuards.subst_pole,
      subst_length,subst_queryRows,subst_weightRows,subst_reportHeightDivisions,
      subst_meshDenominator,subst_leftNumerator,subst_heightNumerator,chargeDenominator,two,one,
      PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using
      bound_congr ex.eqSymm (congrMul (.eqRefl _) read.eqSymm) (.eqRefl _) row
  have source := actual_charge_mass_le_report chargeBody J H R N b A q hA hN hb hU
  have mesh : Γ ⊢[PRAAx] F*Q ≐ S := by dsimp only [F,S,meshDenominator]; ipra_ring
  have hcenter : Γ ⊢[PRAAx] le c W :=
    LeanProofs.IPRA.term_le_sum _ (zero_lt_succ J)
  have centerScaled : Γ ⊢[PRAAx] le c (S*W) :=
    le_trans hcenter (le_congr (one_mul W) (.eqRefl _) (mul_le_mul_right W hS))
  have mass : Γ ⊢[PRAAx] le (ap2 (sumF (chargeRow chargeBody)) (two*U) Z) (S*(W+W+W)) :=
    le_trans (le_congr (.eqRefl _) (congrAdd (congrMul mesh (.eqRefl _)) (.eqRefl _)) source)
      (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (S*(W+W)) centerScaled))
  have comparison : Γ ⊢[PRAAx] le
      (((two*C)*ap2 (sumF (chargeRow chargeBody)) (two*U) Z)*(P*D))
      ((C*(num 3*(W+W)))*(P*E)) :=
    le_congr (by ipra_ring) (by dsimp only [E]; ipra_ring) (mul_le_mul_left (two*C*(P*D)) mass)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hP hE)
    (positive_product _ _ hP hD) comparison full

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalLeftCorrection
