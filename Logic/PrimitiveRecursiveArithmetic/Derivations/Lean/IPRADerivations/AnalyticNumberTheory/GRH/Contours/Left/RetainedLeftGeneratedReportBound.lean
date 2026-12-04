import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportPoleBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.RetainedPrincipalLeftBinMark
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftNonprincipalBinCount
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedAgreement

/-! Supply the original left report bound with the computed signed bin
caps of the principal and generated nonprincipal split programs. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftGeneratedReportBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (bounded)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedHorizontalSelectedDiskScorerCap (principalRoots nonprincipalRoots)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weightDenominator)
open RetainedLeftCommonCharge (chargeBody chargeDenominator bin_caps_of_native_count)
open RetainedLeftComputedBinMask (radiusTable radius_table_in_range)
open RetainedLeftContourFold (queryRows weightRows)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftExteriorFoldBudget (signedBinCaps principal_signed_bin_caps nonprincipal_signed_bin_caps)
open RetainedLeftMarkAggregate (findMark)
open RetainedLeftNonprincipalBinCount (nonprincipal_native_count_caps)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftReportPoleBound (left_pole_bound_at_report_scales)
open RetainedLeftWeightedScore (binCaps reportBudget reportScoreBody reportScoreData weightedChargeMass)
open RetainedPrincipalLeftBinMark (principal_native_caps)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedRightContourRootSum (perRootFold)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original split's affine boundary certificate and both native
weighted-count certificates for its exact computed bin tables. -/
def reportBinCaps (q J R : PTm n) : Fm PTm n :=
  signedBinCaps q J R ⋏
    binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R false) ⋏
    binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R true)

theorem principal_report_bin_caps (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] reportBinCaps q J (principalRoots q J L) := by
  let R := principalRoots q J L
  have countAt (top : Bool) :
      Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R top) :=
    bin_caps_of_native_count mask q J R (computedBinTable J R top) hq
      (principal_native_caps q J L (radiusTable J R top) top hq hL (radius_table_in_range J R top))
  exact .andI (principal_signed_bin_caps q J L hq hL) (.andI (countAt false) (countAt true))

theorem nonprincipal_report_bin_caps (q ordinal J r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hr : Γ ⊢[PRAAx] le (num 550) r) :
    Γ ⊢[PRAAx] reportBinCaps q J (nonprincipalRoots q ordinal J r) := by
  let R := nonprincipalRoots q ordinal J r
  have countAt (top : Bool) :
      Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R top) :=
    bin_caps_of_native_count mask q J R (computedBinTable J R top) hq
      (nonprincipal_native_count_caps q ordinal J r (radiusTable J R top) top hq ho hr (radius_table_in_range J R top))
  exact .andI (nonprincipal_signed_bin_caps q ordinal J r hq ho hr) (.andI (countAt false) (countAt true))

/-- The finite left pole bound at the report's own smoothing width and
passing abscissa. Both generated split branches have this same endpoint. -/
def reportPoleBound (p k y q J R b A : PTm n) : Fm PTm n :=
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
  let V := queryRows J S L U
  let T := weightRows p y h S L U
  let C := ceilingNumerator k y
  let D := unit k*weightDenominator J
  let M := weightedChargeMass chargeBody J h q
  bounded (perRootFold R V T (two*U)) (C*(num 2301*(M+M))) (chargeDenominator*D)

theorem report_height_positive (q y : PTm n) : Γ ⊢[PRAAx] le one (reportJT q y) := by
  unfold reportJT
  exact le_trans (Common.one_le_succ (num 9)) (le_trans (le_add_left _ _) (le_add_right _ _))

/-- The principal split at the prescribed report stage supplies all three
bin certificates on the exact original report rectangle. -/
theorem principal_report_pole_bound (p k n₀ y q b A : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hA : Γ ⊢[PRAAx] le one A)
    (hb : let R := principalRoots q (reportJT q y) (reportLT n₀)
      Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hp : Γ ⊢[PRAAx] le (num 6+num 6*reportLT n₀) p) :
    let J := reportJT q y
    let R := principalRoots q J (reportLT n₀)
    Γ ⊢[PRAAx] reportPoleBound p k y q J R b A := by
  intro J R
  have caps := principal_report_bin_caps q J (reportLT n₀) hq (report_length_paid n₀ hn₀)
  exact left_pole_bound_at_report_scales p k n₀ y q J R b A hy hyn hq (report_height_positive q y) hA
    hb hp caps.andE₁ caps.andE₂.andE₁ caps.andE₂.andE₂

/-- The admissible generated nonprincipal split supplies the same three
bin certificates on the literal original report rectangle. -/
theorem nonprincipal_report_pole_bound (p k n₀ y q ordinal r b A : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hr : Γ ⊢[PRAAx] le (num 550) r) (hA : Γ ⊢[PRAAx] le one A)
    (hb : let R := nonprincipalRoots q ordinal (reportJT q y) r
      Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hp : Γ ⊢[PRAAx] le (num 6+num 6*reportLT n₀) p) :
    let J := reportJT q y
    let R := nonprincipalRoots q ordinal J r
    Γ ⊢[PRAAx] reportPoleBound p k y q J R b A := by
  intro J R
  have caps := nonprincipal_report_bin_caps q ordinal J r hq ho hr
  exact left_pole_bound_at_report_scales p k n₀ y q J R b A hy hyn hq (report_height_positive q y) hA
    hb hp caps.andE₁ caps.andE₂.andE₁ caps.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftGeneratedReportBound
