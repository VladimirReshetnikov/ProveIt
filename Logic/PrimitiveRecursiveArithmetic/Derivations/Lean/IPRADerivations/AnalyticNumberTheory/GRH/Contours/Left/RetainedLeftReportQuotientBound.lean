import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftGeneratedReportBound
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourGuardScaling
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedBudget

/-! Apply the report's actual left pole bound to its unsplit nonprincipal
Horner quotient fold at the same computed passing abscissa. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportQuotientBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalTaylorPrescribedBudget (majorantBits prescribedStage majorant_caps prescribed_stage_eq)
open QuarticTaylorBudgets (strictBinaryLength_positive)
open RetainedContourGuardScaling (real_guard_scale)
open RetainedHorizontalContourFold (retained_fold_eq_of_guard)
open RetainedHorizontalMarkedResidual (height_mesh_positive left_mesh_positive safety_positive)
open RetainedHorizontalNonprincipalCenter (split_success)
open RetainedHorizontalSelectedDiskScorerCap (nonprincipalRoots)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weightDenominator)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftContourClearance (left_denominator_guard)
open RetainedLeftContourFold (queryRows weightRows quotientSample)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftGeneratedReportBound (nonprincipal_report_pole_bound)
open RetainedLeftMarkAggregate (findMark)
open RetainedLeftNonprincipalBinCount (computed_nonprincipal_left_mark)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData weightedChargeMass)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedRightContourRootSum (perRootFold)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal grid scorer stage already pays the nonprincipal split's
precision floor when used as the successor source stage. -/
theorem report_split_stage_paid (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (num 550) (reportSplitStage q J L) := by
  let B := majorantBits q J
  let G := binaryLength (num 128*L)
  let K := prescribedStage q J L
  let r := reportSplitStage q J L
  have powL : Γ ⊢[PRAAx] le (pw two (num 7)) (num 128*L) :=
    le_congr ((Common.mul_one_right (num 128)).eqTrans (pw_numeral 2 7).eqSymm) (.eqRefl _)
      (mul_le_mul_left (num 128) hL)
  have bits : Γ ⊢[PRAAx] le (num 7) G :=
    LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le
      (le_trans powL (binary_length_correct (Γ := Γ) (num 128*L)).andE₁)
  have hb : Γ ⊢[PRAAx] le (num 18) B := (majorant_caps q J hq).andE₁
  have many : Γ ⊢[PRAAx] le (num 1624) K :=
    le_congr (by ipra_ring) (prescribed_stage_eq q J L).eqSymm
      (add_le_add_right (num 4)
        (Common.mul_le_mul hb (add_le_add_left (num 13) (mul_le_mul_left (num 11) bits))))
  have minimum : Γ ⊢[PRAAx] le (num 551) K :=
    le_trans (le_of_eq_add (d := num 1073) (by ipra_ring)) many
  have Kpos : Γ ⊢[PRAAx] le one K := le_trans (Common.one_le_succ (num 550)) minimum
  have read : Γ ⊢[PRAAx] K ≐ succ r := Common.pos_of_one_le Kpos
  exact Order.le_of_lt_succ (le_congr (.eqRefl _) read minimum)

/-- The report uses the same certified left mark for its analytic
estimate and every quotient read on the refined left side. -/
theorem nonprincipal_report_quotient_bound (p k n₀ y q ordinal r b A : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hr : Γ ⊢[PRAAx] le (num 550) r) (hA : Γ ⊢[PRAAx] le one A)
    (hb : let R := nonprincipalRoots q ordinal (reportJT q y) r
      Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hp : Γ ⊢[PRAAx] le (num 6+num 6*reportLT n₀) p) :
    let J := reportJT q y
    let R := nonprincipalRoots q ordinal J r
    let h := reportHT y
    let Q := reportHeightDivisions R
    let N := reportLeftDivisions R J y h
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := findMark (reportScoreBody mask chargeBody) (reportScoreData J h R N chargeDenominator q hi lo)
      J R N (reportBudget chargeBody J h R q)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let C := ceilingNumerator k y
    let D := unit k*weightDenominator J
    let M := weightedChargeMass chargeBody J h q
    Γ ⊢[PRAAx] bounded (quotientSample p y h q ordinal J r S L U) (C*(num 2301*(M+M))) (chargeDenominator*D) := by
  intro J R h Q N lo hi a S L U C D M
  let V := queryRows J S L U
  let T := weightRows p y h S L U
  let E := safetyDenominator R
  have bound : Γ ⊢[PRAAx] bounded (perRootFold R V T (two*U)) (C*(num 2301*(M+M))) (chargeDenominator*D) :=
    nonprincipal_report_pole_bound p k n₀ y q ordinal r b A hy hyn hq ho hr hA hb hp
  have mark := computed_nonprincipal_left_mark q ordinal J h r y h hq ho hr
  have guard := real_guard_scale A R J (leftNumerator N Q a) (meshDenominator N Q) one E mark.andE₂.andE₁
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ hA (positive_product _ _
      (positive_product _ _ (Common.one_le_succ (num 7)) (left_mesh_positive R J y h)) (height_mesh_positive R))
  have success := split_success q ordinal J r hq ho hr
  have entries := left_denominator_guard q ordinal J r S L U one E hS (le_refl one) (safety_positive R) success guard
  have read := retained_fold_eq_of_guard q ordinal J r V T (two*U) success entries
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) bound

/-- The actual report checker and the exact left quotient fold use the
same prescribed source stage for the generated nonprincipal packet. -/
theorem nonprincipal_prescribed_report_quotient_bound (p k n₀ y q ordinal b A : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hA : Γ ⊢[PRAAx] le one A)
    (hb : let J := reportJT q y
      let R := nonprincipalRoots q ordinal J (reportSplitStage q J (reportLT n₀))
      Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hp : Γ ⊢[PRAAx] le (num 6+num 6*reportLT n₀) p) :
    let J := reportJT q y
    let r := reportSplitStage q J (reportLT n₀)
    let R := nonprincipalRoots q ordinal J r
    let h := reportHT y
    let Q := reportHeightDivisions R
    let N := reportLeftDivisions R J y h
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := findMark (reportScoreBody mask chargeBody) (reportScoreData J h R N chargeDenominator q hi lo)
      J R N (reportBudget chargeBody J h R q)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let C := ceilingNumerator k y
    let D := unit k*weightDenominator J
    let M := weightedChargeMass chargeBody J h q
    Γ ⊢[PRAAx] bounded (quotientSample p y h q ordinal J r S L U) (C*(num 2301*(M+M))) (chargeDenominator*D) := by
  intro J r R
  have guard := report_split_stage_paid q J (reportLT n₀) hq (strictBinaryLength_positive (two*n₀))
  exact nonprincipal_report_quotient_bound p k n₀ y q ordinal r b A hy hyn hq ho guard hA hb hp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportQuotientBound
