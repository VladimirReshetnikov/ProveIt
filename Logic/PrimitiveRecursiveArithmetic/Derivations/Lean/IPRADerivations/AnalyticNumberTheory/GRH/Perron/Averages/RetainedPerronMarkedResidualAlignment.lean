import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronMarkedReturnedAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedComputedMarkedResidual

/-! The marked Perron and residual estimates on one literal sampled rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMarkedResidualAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterMachinFullTurnName (fullTurnName)
open ComplexQuarticDyadicTail (dyadic)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul qzero canonical)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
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
open RetainedPerronTurnNormalization (normalizeContour normalize_contour_residue_formula)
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
open RetainedSelectedSignedContour (horizontalSample)
open RetainedSignedGaussianResidual (value residues)
open RetainedUniformRootPhaseCaps (capOfRoots)
open RetainedTaylorRightEdgeSplitMargin (buffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst foldData
ipra_subst quotientFold [subst_foldData]
ipra_subst buffer
ipra_subst quotientSample [two, subst_quotientFold, subst_queryRows, subst_weightRows, subst_segment, subst_buffer]

/-- The sampled rectangle and the clocks used by its contour folds. -/
structure MarkedContourSchedule (n : ℕ) where
  observation : PTm n
  splitHeight : PTm n
  splitStage : PTm n
  windowHeight : PTm n
  denominator : PTm n
  leftNumerator : PTm n
  heightNumerator : PTm n
  rowClock : PTm n
  turnClock : PTm n

universe u

private def usingMarkedContourSchedule {α : Sort u} (v y h q o : PTm n)
    (use : MarkedContourSchedule n → α) : α :=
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
  use ⟨s, J, k, H, A*S, A*L, A*U, K, t⟩

/-- Compute the marked schedule once for the contour and Perron estimates. -/
def markedContourSchedule (v y h q o : PTm n) : MarkedContourSchedule n :=
  usingMarkedContourSchedule v y h q o id

/-- Compute both estimates on the same returned split, marked rectangle,
physical mesh, row-weight clock and Machin precision. The right-edge term in the residual
is the one compared to the finite sampled average. -/
theorem computed_marked_right_and_residual (v y h q o z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) :
    let c := markedContourSchedule v y h q o
    Γ ⊢[PRAAx] distanceBounded
      (value (c.turnClock+num 3) c.rowClock y h q o c.splitHeight c.splitStage c.windowHeight
        c.denominator c.leftNumerator c.heightNumerator) qzero one (unit v) ⋏
    distanceBounded (normalizeContour c.turnClock z (quotientSample c.rowClock y h q o
      c.splitHeight c.splitStage c.denominator c.windowHeight c.heightNumerator))
      (sampledAverage c.observation y h q o) one (unit v) := by
  change usingMarkedContourSchedule v y h q o (fun c =>
    Γ ⊢[PRAAx] distanceBounded
      (value (c.turnClock+num 3) c.rowClock y h q o c.splitHeight c.splitStage c.windowHeight
        c.denominator c.leftNumerator c.heightNumerator) qzero one (unit v) ⋏
    distanceBounded (normalizeContour c.turnClock z (quotientSample c.rowClock y h q o
      c.splitHeight c.splitStage c.denominator c.windowHeight c.heightNumerator))
      (sampledAverage c.observation y h q o) one (unit v))
  unfold usingMarkedContourSchedule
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

/-- The original signed side combination after the right edge is removed.
The remaining three edges carry their original orientation. -/
def signedResidueAverage (t z K y h q o J k S L U : PTm n) : PTm n :=
  let bottom := horizontalSample K y h q o J k S L zero U
  let top := horizontalSample K y h q o J k S L U zero
  let left := RetainedLeftContourFold.quotientSample K y h q o J k S L U
  let I := reciprocal (ap2 fullTurnName t z)
  qsub (qmul I (qsub (qsub bottom top) left)) (residues K y h q o J k S L U)

/-- The shared-clock contour estimates imply the signed formula for the
original sampled smoothed prime-power average, with the two error budgets added. -/
theorem sampled_average_against_signed_residue (t z s K y h q o J k H S L U E F D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (residual : Γ ⊢[PRAAx] distanceBounded (value (t+num 3) K y h q o J k H S L U) qzero E D)
    (right : Γ ⊢[PRAAx] distanceBounded
      (normalizeContour t z (quotientSample K y h q o J k S H U)) (sampledAverage s y h q o) F D) :
    Γ ⊢[PRAAx] distanceBounded (sampledAverage s y h q o)
      (signedResidueAverage t z K y h q o J k S L U) (F+E) D := by
  let bottom := horizontalSample K y h q o J k S L zero U
  let top := horizontalSample K y h q o J k S L U zero
  let left := RetainedLeftContourFold.quotientSample K y h q o J k S L U
  let R := residues K y h q o J k S L U
  let Q := quotientSample K y h q o J k S H U
  have canonicalResidues : Γ ⊢[PRAAx] canonical R := by
    unfold R residues RetainedRectangleResidueSampling.residueFold
    exact GaussianRationalFiniteSum.sum_canonical _ _ _
  have formula := normalize_contour_residue_formula t z bottom top Q left R E D hD canonicalResidues residual
  exact distance_triangle_same (sampledAverage s y h q o) (normalizeContour t z Q)
    (signedResidueAverage t z K y h q o J k S L U) F E D hD (distance_symmetric _ _ _ _ hD right) formula

/-- The actual marked schedule gives the residue and side-edge formula with
error at most two over the requested dyadic denominator. -/
theorem computed_marked_signed_residue_average (v y h q o z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) :
    let c := markedContourSchedule v y h q o
    Γ ⊢[PRAAx] distanceBounded (sampledAverage c.observation y h q o)
      (signedResidueAverage c.turnClock z c.rowClock y h q o c.splitHeight c.splitStage
        c.denominator c.leftNumerator c.heightNumerator) two (unit v) := by
  intro c
  have estimates := computed_marked_right_and_residual v y h q o z hq ho hy hh
  have formula := sampled_average_against_signed_residue c.turnClock z c.observation c.rowClock y h q o
    c.splitHeight c.splitStage c.windowHeight c.denominator c.leftNumerator c.heightNumerator
    one one (unit v) (unit_positive v) estimates.andE₁ estimates.andE₂
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) formula

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMarkedResidualAlignment
