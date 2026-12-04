import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronMarkedReturnedAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedComputedMarkedResidual

/-! The marked Perron and residual estimates on one literal sampled rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMarkedResidualAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ComplexQuarticDyadicTail (dyadic)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qzero)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSumSegments (subst_segment)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots)
open RetainedComputedMarkedResidual (computed_report_residual_at)
open RetainedHorizontalMarkSearch (findMark)
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedLeftBinMask (mask dataTable)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftComputedBinMask (radiusTable)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget)
open RetainedPerronCommonClosureMesh (commonClosureRefinement common_refinement_for_root_mesh)
open RetainedPerronCommonCutoffClocks
  (commonRefinementBudgetAtHeight commonTurnPrecision common_refinement_budget_at_height_positive)
open RetainedPerronMarkedReturnedAverage (computed_marked_right_average_with_clocks)
open RetainedPerronMixedGeometry (closingPrecisionAtHeight closing_geometry_guards)
open RetainedPerronMixedPayments (closingHeight closingWindingIndex)
open RetainedPerronReturnedClock (returnedMarkedObservation)
open RetainedPerronTurnNormalization (normalizeContour)
open RetainedPrimePowerEulerName (shell)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedRightContourIntegration (quotientSample)
open RetainedRightContourRootSum (foldData quotientFold subst_queryRows subst_weightRows)
open RetainedRightContourValueTransfer (valueClock)
open RetainedRightPerronSmoothedAverage (sampledAverage)
open RetainedRightReturnedEulerQuotient (comparisonStage original_split_floor)
open RetainedRootPhaseSchedule (clock refinement_positive)
open RetainedScheduledContourResidual (precisionDenominator)
open RetainedScheduledOccurrenceContour (kernelPrecision meshFactor sampleClockAt)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions safetyDenominator)
open RetainedSignedGaussianResidual (value)
open RetainedUniformRootPhaseCaps (capOfRoots)
open RetainedTaylorRightEdgeSplitMargin (buffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst foldData
ipra_subst quotientFold [subst_foldData]
ipra_subst buffer
ipra_subst quotientSample [two, subst_quotientFold, subst_queryRows, subst_weightRows, subst_segment, subst_buffer]

/-- Compute both estimates on the same returned split, marked rectangle,
physical mesh, row-weight clock and Machin precision. The right-edge term in the residual
is the one compared to the finite sampled average. -/
theorem computed_marked_right_and_residual (v y h q o z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) :
    let v' := succ v
    let b := pw (y+h) (num 3)+pw y (num 3)
    let s := returnedMarkedObservation b y h v'
    let J := closingHeight b s v'
    let H := succ J
    let r := succ (succ (valueClock v' y h H))
    let k := comparisonStage r q J
    let O := entry (block q) o
    let R := roots (sndT O) q (fstT O) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let leftScore := reportScoreBody mask chargeBody
    let top := dataTable J R (radiusTable J R true) true
    let bottom := dataTable J R (radiusTable J R false) false
    let leftData := reportScoreData J H R N chargeDenominator q top bottom
    let leftBudget := reportBudget chargeBody J H R q
    let a := RetainedLeftMarkAggregate.findMark leftScore leftData J R N leftBudget
    let mark := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M mark
    let D := unit v
    let V := precisionDenominator R D
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let Q := commonDenominator R
    let pRes := kernelPrecision C y h (safetyDenominator R+Q) H V
    let pPerron := closingPrecisionAtHeight b s v' H H
    let G := two*shell s
    let T := closingWindingIndex s v'
    let F := commonRefinementBudgetAtHeight pPerron y h G J J S U H T (dyadic (shell s))
    let P := meshFactor C pRes B H J y h V R
    let P' := commonClosureRefinement J J S U (F*P)
    let A := P'*Q
    let K := pPerron+sampleClockAt C pRes B H J y h V R S P'
    let tPerron := commonTurnPrecision pPerron y h G J J S H T (dyadic (shell s))
    let t := tPerron+clock C V
    Γ ⊢[PRAAx] distanceBounded (value (t+num 3) K y h q o J k H (A*S) (A*L) (A*U)) qzero one D ⋏
      distanceBounded (normalizeContour t z (quotientSample K y h q o J k (A*S) H (A*U)))
        (sampledAverage s y h q o) one D := by
  intro v' b s J H r k O R N M leftScore top bottom leftData leftBudget a mark S L U D V B C Q pRes pPerron G T F P P' A K tPerron t
  have hJ : Γ ⊢[PRAAx] le one J :=
    le_trans Common.one_le_two (closing_geometry_guards (Γ := Γ) b s v').andE₁
  have hH : Γ ⊢[PRAAx] le H (J+num 8) :=
    le_congr (by dsimp only [H]; ipra_ring) (.eqRefl _)
      (add_le_add_left J (le_of_eq_add (d := num 7) (by ipra_ring) : Γ ⊢[PRAAx] le one (num 8)))
  have hk := original_split_floor r q J k (le_succ_self (Γ := Γ) k)
  have budget : Γ ⊢[PRAAx] le one F :=
    common_refinement_budget_at_height_positive pPerron y h G J J S U H T (dyadic (shell s))
      (unit_positive (two*shell s))
  have mesh : Γ ⊢[PRAAx] le one P := refinement_positive _ _ _ _ _ _
  have alignment := common_refinement_for_root_mesh J J S U F P Q budget mesh (common_denominator_positive R)
  have residual := computed_report_residual_at y h q o J k H D P' K t z hy hh hq ho
    hJ (le_refl H) hH hk (unit_positive v) alignment.andE₂.andE₁ (le_add_left _ _) (le_add_left _ _)
  have right := computed_marked_right_average_with_clocks v y h q o z K ((F*P)*Q) t
    hq ho hy hh (le_add_right _ _) alignment.andE₁ (le_add_right _ _)
  let A' := commonClosureRefinement J J S U ((F*P)*Q)
  have edge : Γ ⊢[PRAAx] quotientSample K y h q o J k (A'*S) H (A'*U) ≐
      quotientSample K y h q o J k (A*S) H (A*U) := by
    ipra_congr (quotientSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [.eqRefl K, .eqRefl y, .eqRefl h, .eqRefl q, .eqRefl o, .eqRefl J, .eqRefl k,
        congrMul alignment.andE₂.andE₂ (.eqRefl S), .eqRefl H, congrMul alignment.andE₂.andE₂ (.eqRefl U)]
  have normalized : Γ ⊢[PRAAx] normalizeContour t z (quotientSample K y h q o J k (A'*S) H (A'*U)) ≐
      normalizeContour t z (quotientSample K y h q o J k (A*S) H (A*U)) :=
    qmul_congr (.eqRefl _) (negative_congr edge)
  exact .andI residual.andE₂.andE₂.andE₂.andE₂
    (distance_congr normalized (.eqRefl _) (.eqRefl _) (.eqRefl _) right)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMarkedResidualAlignment
