import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkedResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftNonprincipalBinCount

/-! The scheduled contour residual at the actual two computed cost marks. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedComputedMarkedResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength)
open NonprincipalExponentTaylorSplit (roots)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalMarkedResidual (marked_report_residual_at)
open RetainedHorizontalPassingMark (accepts)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedLeftBinMask (mask dataTable)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftComputedBinMask (radiusTable)
open RetainedLeftNonprincipalBinCount (computed_nonprincipal_left_mark)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget)
open RetainedNonprincipalCircleCap (actual_nonprincipal_mark)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedRootPhaseSchedule (clock)
open RetainedScheduledContourResidual (precisionDenominator)
open RetainedScheduledOccurrenceContour (kernelPrecision meshFactor scaleFactor sampleClock sampleClockAt)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedSignedGaussianResidual (value)
open RetainedUniformRootPhaseCaps (capOfRoots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original signed residual uses the computed left score at its own
weight breakpoint and the analytic chart at its own height. -/
theorem computed_report_residual_at_weight_height (y h q ordinal J k H Hleft D F K t z : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hD : Γ ⊢[PRAAx] le one D) :
    let O := entry (block q) ordinal
    let R := roots (sndT O) q (fstT O) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let leftScore := reportScoreBody mask chargeBody
    let pTop := dataTable J R (radiusTable J R true) true
    let pBot := dataTable J R (radiusTable J R false) false
    let leftData := reportScoreData J Hleft R N chargeDenominator q pTop pBot
    let leftBudget := reportBudget chargeBody J Hleft R q
    let a := RetainedLeftMarkAggregate.findMark leftScore leftData J R N leftBudget
    let aTop := radiusMark J R true
    let aBot := radiusMark J R false
    let b := findMark q J R aTop aBot
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    let E := safetyDenominator R
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := F*commonDenominator R
    (Γ ⊢[PRAAx] le (meshFactor C p B H J y h V R) F) →
    (Γ ⊢[PRAAx] le (sampleClockAt C p B H J y h V R S F) K) →
    (Γ ⊢[PRAAx] le (clock C V) t) →
    (Γ ⊢[PRAAx] le a N ⋏ le b M ⋏ le (inst2 leftScore a leftData) leftBudget ⋏
      accepts q J R aTop aBot b ⋏
      distanceBounded (value (t+num 3) K y h q ordinal J k H (A*S) (A*L) (A*U)) qzero one D) := by
  intro O R N M leftScore pTop pBot leftData leftBudget a aTop aBot b S L U E B C V W p A hFpaid hK htClock
  have left := computed_nonprincipal_left_mark q ordinal J Hleft k y h hq ho hk
  have horizontal := actual_nonprincipal_mark q ordinal J k hq ho hk
  have hs := RetainedHorizontalNonprincipalCenter.split_success q ordinal J k hq ho hk
  have residual := marked_report_residual_at y h q ordinal J k H a aTop aBot D F K t z
    hy hh hq ho hJ hWin hH hk hD hs hFpaid hK htClock left.andE₁ horizontal.andE₁ left.andE₂.andE₁
  exact .andI left.andE₁ (.andI horizontal.andE₁ (.andI left.andE₂.andE₂ residual))

/-- The actual computed cost marks continue to pay their certificates
when the original signed residual uses a common mesh and later clocks. -/
theorem computed_report_residual_at (y h q ordinal J k H D F K t z : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hD : Γ ⊢[PRAAx] le one D) :
    let O := entry (block q) ordinal
    let R := roots (sndT O) q (fstT O) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let leftScore := reportScoreBody mask chargeBody
    let pTop := dataTable J R (radiusTable J R true) true
    let pBot := dataTable J R (radiusTable J R false) false
    let leftData := reportScoreData J H R N chargeDenominator q pTop pBot
    let leftBudget := reportBudget chargeBody J H R q
    let a := RetainedLeftMarkAggregate.findMark leftScore leftData J R N leftBudget
    let aTop := radiusMark J R true
    let aBot := radiusMark J R false
    let b := findMark q J R aTop aBot
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    let E := safetyDenominator R
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := F*commonDenominator R
    (Γ ⊢[PRAAx] le (meshFactor C p B H J y h V R) F) →
    (Γ ⊢[PRAAx] le (sampleClockAt C p B H J y h V R S F) K) →
    (Γ ⊢[PRAAx] le (clock C V) t) →
    (Γ ⊢[PRAAx] le a N ⋏ le b M ⋏ le (inst2 leftScore a leftData) leftBudget ⋏
      accepts q J R aTop aBot b ⋏
      distanceBounded (value (t+num 3) K y h q ordinal J k H (A*S) (A*L) (A*U)) qzero one D) :=
  computed_report_residual_at_weight_height y h q ordinal J k H H D F K t z hy hh hq ho hJ hWin hH hk hD

/-- Both cost marks and all refinement clocks are computed for a common
rectangle with independent chart and left score heights. -/
theorem computed_report_residual_weight_height (y h q ordinal J k H Hleft D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hD : Γ ⊢[PRAAx] le one D) :
    let O := entry (block q) ordinal
    let R := roots (sndT O) q (fstT O) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let leftScore := reportScoreBody mask chargeBody
    let pTop := dataTable J R (radiusTable J R true) true
    let pBot := dataTable J R (radiusTable J R false) false
    let leftData := reportScoreData J Hleft R N chargeDenominator q pTop pBot
    let leftBudget := reportBudget chargeBody J Hleft R q
    let a := RetainedLeftMarkAggregate.findMark leftScore leftData J R N leftBudget
    let aTop := radiusMark J R true
    let aBot := radiusMark J R false
    let b := findMark q J R aTop aBot
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    let E := safetyDenominator R
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    Γ ⊢[PRAAx] le a N ⋏ le b M ⋏ le (inst2 leftScore a leftData) leftBudget ⋏
      accepts q J R aTop aBot b ⋏
      distanceBounded (value (clock C V+num 3) K y h q ordinal J k H (A*S) (A*L) (A*U)) qzero one D := by
  intro O R N M leftScore pTop pBot leftData leftBudget a aTop aBot b S L U E B C V W p A K
  exact computed_report_residual_at_weight_height y h q ordinal J k H Hleft D
    (meshFactor C p B H J y h V R) K (clock C V) zero hy hh hq ho hJ hWin hH hk hD
    (le_refl _) (le_refl _) (le_refl _)

/-- The actual generated nonprincipal split pays both selected costs and
has a scheduled signed residual at most `1/D` on that same rectangle. -/
theorem computed_report_residual (y h q ordinal J k H D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hD : Γ ⊢[PRAAx] le one D) :
    let O := entry (block q) ordinal
    let R := roots (sndT O) q (fstT O) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let leftScore := reportScoreBody mask chargeBody
    let pTop := dataTable J R (radiusTable J R true) true
    let pBot := dataTable J R (radiusTable J R false) false
    let leftData := reportScoreData J H R N chargeDenominator q pTop pBot
    let leftBudget := reportBudget chargeBody J H R q
    let a := RetainedLeftMarkAggregate.findMark leftScore leftData J R N leftBudget
    let aTop := radiusMark J R true
    let aBot := radiusMark J R false
    let b := findMark q J R aTop aBot
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    let E := safetyDenominator R
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    Γ ⊢[PRAAx] le a N ⋏ le b M ⋏ le (inst2 leftScore a leftData) leftBudget ⋏
      accepts q J R aTop aBot b ⋏
      distanceBounded (value (clock C V+num 3) K y h q ordinal J k H (A*S) (A*L) (A*U)) qzero one D :=
  computed_report_residual_weight_height y h q ordinal J k H H D hy hh hq ho hJ hWin hH hk hD

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedComputedMarkedResidual
