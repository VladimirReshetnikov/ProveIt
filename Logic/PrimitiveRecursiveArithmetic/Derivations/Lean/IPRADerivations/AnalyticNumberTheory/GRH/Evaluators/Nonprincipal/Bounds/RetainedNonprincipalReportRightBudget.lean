import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalRightAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportQuotientBound
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportSamplerClock

/-! Isolate the right edge at the original nonprincipal report scales
using the checked left quotient budget on the same sampled rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportRightBudget

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterMachinPhaseAlgebra (twiceImaginary)
open CharacterPiObservation (piSample)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open QuarticTaylorBudgets (strictBinaryLength_positive)
open RetainedComputedMarkedResidual (computed_report_residual_weight_height)
open RetainedCrossedRootReportScale (report_smoothing_guards)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalMarkedResidual (height_mesh_positive left_mesh_positive)
open RetainedHorizontalSelectedDiskScorerCap (nonprincipalRoots)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftGeneratedReportBound (report_height_positive)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftReportQuotientBound (report_split_stage_paid nonprincipal_prescribed_report_quotient_bound)
open RetainedLeftReportSamplerClock (report_left_clock_le_sample_clock)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget weightedChargeMass)
open RetainedNonprincipalRightAverage (rightTarget right_sample_distance)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedRightContourIntegration (quotientSample)
open RetainedRootPhaseSchedule (clock)
open RetainedScheduledContourResidual (precisionDenominator)
open RetainedScheduledOccurrenceContour (kernelPrecision scaleFactor sampleClock scale_factor_positive)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedSelectedSignedContour (horizontalSample)
open RetainedSignedGaussianResidual (residues)
open RetainedUniformRootPhaseCaps (capOfRoots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The right-edge target after paying the left quotient in the radius. -/
def residueHorizontalTarget (r p y h q ordinal J k S L U : PTm n) : PTm n :=
  let bottom := horizontalSample p y h q ordinal J k S L zero U
  let top := horizontalSample p y h q ordinal J k S L U zero
  let residue := qmul (residues p y h q ordinal J k S L U) (qmul twiceImaginary (piSample r))
  qsub residue (qsub bottom top)

private theorem target_difference (r p y h q ordinal J k S L U : PTm n) :
    Γ ⊢[PRAAx] qsub (rightTarget r p y h q ordinal J k S L U)
      (residueHorizontalTarget r p y h q ordinal J k S L U) ≐
      RetainedLeftContourFold.quotientSample p y h q ordinal J k S L U := by
  let bottom := horizontalSample p y h q ordinal J k S L zero U
  let top := horizontalSample p y h q ordinal J k S L U zero
  let residue := qmul (residues p y h q ordinal J k S L U) (qmul twiceImaginary (piSample r))
  let left := RetainedLeftContourFold.quotientSample p y h q ordinal J k S L U
  exact (sum_difference_cancel_right (qadd residue left) residue (GaussianRationalMetric.qnegative (qsub bottom top))).eqTrans
    (GaussianRationalSyntheticDivision.qadd_sub_cancel residue left
      (GaussianRationalFiniteSum.sum_canonical _ _ _))

/-- At either original input cutoff, the same computed marks and row
clock give the right-edge comparison with both horizontal samples and
the crossed residue sum. Its radius pays the literal left quotient once
and adds the scheduled signed residual tolerance. -/
theorem right_distance_at_report_scales (k n₀ y q ordinal H D : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8)) (hD : Γ ⊢[PRAAx] le one D) :
    let h := reportHT y
    let J := reportJT q y
    let s := reportSplitStage q J (reportLT n₀)
    let R := nonprincipalRoots q ordinal J s
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
      (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let p := kernelPrecision C y h (safetyDenominator R+commonDenominator R) H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    let t := clock C V+num 3
    let W := weightedChargeMass chargeBody J h q
    let E := chargeDenominator*(unit k*weightDenominator J)
    let F := ceilingNumerator k y*(num 2301*(W+W))
    Γ ⊢[PRAAx] distanceBounded (quotientSample K y h q ordinal J s (A*S) H (A*U))
      (residueHorizontalTarget t K y h q ordinal J s (A*S) (A*L) (A*U)) (one*E+F*D) (D*E) := by
  intro h J s R N M lo hi a b S L U B C V p A K t W E F
  have hy₃ : Γ ⊢[PRAAx] le (num 3) y :=
    le_trans (le_of_eq_add (d := num 97) (by ipra_ring)) hy
  have hy₁ := le_trans (Common.one_le_succ (num 2)) hy₃
  have hh := (report_smoothing_guards y hy).andE₁
  have hJ := report_height_positive (Γ := Γ) q y
  have hH₁ := le_trans (Common.one_le_succ (Γ := Γ) J) hWin
  have hs := report_split_stage_paid q J (reportLT n₀) hq (strictBinaryLength_positive (two*n₀))
  have checked := computed_report_residual_weight_height y h q ordinal J s H h D
    hy₁ hh hq ho hJ hWin hH hs hD
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 7)) (left_mesh_positive R J y h))
    (height_mesh_positive R)
  have hp := report_left_clock_le_sample_clock C p n₀ y h H J V R S hy₃ hny hh hH₁ hS
  have hA := scale_factor_positive (Γ := Γ) C p B H J y h V R
  have left : Γ ⊢[PRAAx] bounded
      (RetainedLeftContourFold.quotientSample K y h q ordinal J s (A*S) (A*L) (A*U)) F E :=
    nonprincipal_prescribed_report_quotient_bound K k n₀ y q ordinal b A
      hy hyn hq ho hA checked.andE₂.andE₁ hp
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 15))
    (positive_product _ _ (unit_positive k) (weight_denominator_positive J))
  exact distance_triangle _ _ _ _ _ _ _ hD hE
    (right_sample_distance t K y h q ordinal J s H (A*S) (A*L) (A*U)
      one D hD checked.andE₂.andE₂.andE₂.andE₂)
    (bound_congr (target_difference t K y h q ordinal J s (A*S) (A*L) (A*U)).eqSymm
      (.eqRefl _) (.eqRefl _) left)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportRightBudget
