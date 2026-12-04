import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftGeneratedReportBound
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedPrincipalLeftCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftSignedKernelWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedCorrectedContourEdges
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportSamplerClock
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalScheduledPoleResidual

/-! The actual sign-corrected principal left quotient at the original report scales. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalReportLeftBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRootSchedule (binaryLength)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalScheduledPoleResidual (computed_principal_pole_residual_weight_height)
open PrincipalPoleContourGuards (pole)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedContourAppendPoint (appendPoint)
open RetainedCorrectedContourEdges (corrected_appended_edge)
open RetainedCrossedRootReportScale (report_smoothing_guards report_dyadic_guards)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalMarkedResidual (height_mesh_positive left_mesh_positive)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftContourFold (queryRows weightRows)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftGeneratedReportBound (report_height_positive principal_report_pole_bound)
open RetainedLeftLowBinNumerator (clock_of_dyadic_endpoint)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftReportSamplerClock (report_left_clock_le_sample_clock)
open RetainedLeftSignedKernelWeight (actual_left_signed_weight_bounds)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData weightedChargeMass)
open RetainedPrincipalLeftBinMark (principalRoots computed_principal_left_mark)
open RetainedPrincipalLeftCorrection (fixed_pole_left_fold_bound)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator crossingBit)
open RetainedRootPhaseSchedule (clock)
open RetainedRootSignedResidual (correctedTableValue)
open RetainedRightContourRootSum (perRootFold rootContribution)
open RetainedScheduledOccurrenceContour (kernelPrecision scaleFactor sampleClock scale_factor_positive)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedUniformRootPhaseCaps (capOfRoots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact principal left edge in the sign-corrected report has
coefficient 2304 with the same native two-sided bin charge. -/
theorem principal_corrected_left_bound (p k n₀ y q b A : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hA : Γ ⊢[PRAAx] le one A)
    (hb : let J := reportJT q y
      let R := principalRoots q J (reportLT n₀)
      Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hp : Γ ⊢[PRAAx] le (num 6+num 6*reportLT n₀) p) :
    let h := reportHT y
    let J := reportJT q y
    let R := principalRoots q J (reportLT n₀)
    let N := reportLeftDivisions R J y h
    let Q := reportHeightDivisions R
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
      (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    let P := appendPoint R (pole J)
    let C := ceilingNumerator k y
    let D := unit k*weightDenominator J
    let M := weightedChargeMass chargeBody J h q
    Γ ⊢[PRAAx] bounded
      (qsub (perRootFold P V T (two*U)) (qmul (radiusPoint two one) (rootContribution P V T (two*U) (length R))))
      (C*(num 2304*(M+M))) (chargeDenominator*D) := by
  intro h J R N Q lo hi a S L U V T P C D M
  have hy₁ := le_trans (Common.one_le_succ (Γ := Γ) (num 99)) hy
  have height := report_height_positive (Γ := Γ) q y
  have lengthPaid := report_length_paid (Γ := Γ) n₀ hn₀
  have mark := computed_principal_left_mark q J h (reportLT n₀) y h hq lengthPaid
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hQ := height_mesh_positive (Γ := Γ) R
  have hU : Γ ⊢[PRAAx] le one U := positive_product _ _ hA (positive_product _ _
    (le_trans (positive_product _ _ height hQ) (le_add_right _ _))
    (positive_product _ _ (Common.one_le_succ (num 7)) hN))
  have guards := report_smoothing_guards y hy
  have hp₃ : Γ ⊢[PRAAx] le (num 3) p :=
    le_trans (le_of_eq_add (d := num 3+num 6*reportLT n₀) (by ipra_ring)) hp
  have clock := clock_of_dyadic_endpoint p (y+h) (reportLT n₀)
    (report_dyadic_guards n₀ y hy hyn).andE₂.andE₂ hp
  have weights := actual_left_signed_weight_bounds p k y h J h R N a b A hy₁ guards.andE₁ hA hN
    mark.andE₁ hb guards.andE₂.andE₂.andE₁ (le_refl h) guards.andE₁ guards.andE₂.andE₁ hp₃ clock
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (unit_positive k) (weight_denominator_positive J)
  have hE : Γ ⊢[PRAAx] le one (chargeDenominator*D) :=
    positive_product _ _ (Common.one_le_succ (num 15)) hD
  have original : Γ ⊢[PRAAx] bounded (perRootFold R V T (two*U))
      (C*(num 2301*(M+M))) (chargeDenominator*D) :=
    principal_report_pole_bound p k n₀ y q b A hn₀ hy hyn hq hA hb hp
  have fixed : Γ ⊢[PRAAx] bounded (rootContribution P V T (two*U) (length R))
      (C*(num 3*(M+M))) (chargeDenominator*D) :=
    fixed_pole_left_fold_bound p y h q J h R N a b A C D hq hA hN mark.andE₁ hb hU hD weights
  exact bound_congr (corrected_appended_edge R (pole J) V T (two*U)).eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ hE original (bounded_negative _ _ _ hE fixed))

/-- At the actual corrected principal clock, the marked residual and its
left-edge budget hold together, with the same appended point and mesh. -/
theorem principal_left_and_residual_at_report_scales (k n₀ y q H D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q)
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hD : Γ ⊢[PRAAx] le one D) :
    let h := reportHT y
    let J := reportJT q y
    let R := principalRoots q J (reportLT n₀)
    let N := reportLeftDivisions R J y h
    let Q := reportHeightDivisions R
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
      (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N Q
    let X := leftNumerator N Q a
    let U := heightNumerator J N Q b
    let P := appendPoint R (pole J)
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U P
    let V := succ ((length P+two)*two*D)
    let p := kernelPrecision C y h (safetyDenominator R+commonDenominator P) H V
    let A := scaleFactor C p B H J y h V P
    let K := sampleClock C p B H J y h V P S
    let Xs := queryRows J (A*S) (A*X) (A*U)
    let Ts := weightRows K y h (A*S) (A*X) (A*U)
    let M := weightedChargeMass chargeBody J h q
    Γ ⊢[PRAAx] distanceBounded (correctedTableValue (clock C V+num 3) K y h J S X U A H P (length R))
      qzero one D ⋏ (crossingBit J S X U (entry P (length R)) ≐ one) ⋏
      bounded (qsub (perRootFold P Xs Ts (two*(A*U)))
        (qmul (radiusPoint two one) (rootContribution P Xs Ts (two*(A*U)) (length R))))
        (ceilingNumerator k y*(num 2304*(M+M))) (chargeDenominator*(unit k*weightDenominator J)) := by
  intro h J R N Q lo hi a b S X U P B C V p A K Xs Ts M
  have hy := le_trans hn₀ hny
  have hy₃ : Γ ⊢[PRAAx] le (num 3) y :=
    le_trans (le_of_eq_add (d := num 97) (by ipra_ring)) hy
  have hy₁ := le_trans (Common.one_le_succ (num 2)) hy₃
  have hh := (report_smoothing_guards y hy).andE₁
  have hJ := report_height_positive (Γ := Γ) q y
  have hH₁ := le_trans (Common.one_le_succ (Γ := Γ) J) hWin
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 7)) (left_mesh_positive R J y h))
    (height_mesh_positive R)
  have hA := scale_factor_positive (Γ := Γ) C p B H J y h V P
  have checked := computed_principal_pole_residual_weight_height y h q J (reportLT n₀) H h D
    hy₁ hh hq (report_length_paid n₀ hn₀) hJ hWin hH hD
  have paid := report_left_clock_le_sample_clock C p n₀ y h H J V P S hy₃ hny hh hH₁ hS
  have left := principal_corrected_left_bound K k n₀ y q b A hn₀ hy hyn hq hA
    checked.andE₂.andE₁ paid
  have residual := checked.andE₂.andE₂.andE₂.andE₂
  exact .andI residual.andE₁ (.andI residual.andE₂ left)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalReportLeftBudget
