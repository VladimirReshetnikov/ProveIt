import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedCorrectedContourEdges
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalPoleCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalResidueSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronTurnNormalization

/-! The literal normalized principal right edge, centered at the actual pole main term. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCenteredContour

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalMetric (qsub distanceBounded qsub_canonical)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open RetainedRectangleAntiderivative (signed)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (perRootFold rootContribution)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (residueFold residueRow)
open RetainedRootSignedResidual (correctedTableValue)
open RetainedContourAppendPoint (appendPoint)
open RetainedCorrectedContourEdges (corrected_table_edges)
open PrincipalPoleContourGuards (pole)
open RetainedPrincipalResidueSplit (corrected_residue_split)
open RetainedPrincipalPoleCenter (center appended_pole_against_center)
open RetainedRightContourKernelError (phaseBudget)
open RetainedPerronTurnNormalization (normalizeContour normalize_contour_residue_formula)
open CharacterMachinFullTurnName (fullTurnName)
open CharacterMachinPhaseAlgebra (twiceImaginary)
open CharacterPiObservation (piSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The computed principal residual and crossing test supply these two local
premises. The conclusion keeps the original side folds and original root mask,
with an exact center and separate contour and pole sampling costs. -/
theorem normalized_right_against_center (v z K y h J S X U F H R E D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (hit : Γ ⊢[PRAAx] crossingBit J S X U (entry (appendPoint R (pole J)) (length R)) ≐ one)
    (near : Γ ⊢[PRAAx] distanceBounded
      (correctedTableValue (v+num 3) K y h J S X U F H (appendPoint R (pole J)) (length R)) qzero E D) :
    let Q := appendPoint R (pole J)
    let T := F*S
    let X' := F*X
    let U' := F*U
    let W := rowCount T X'
    let M := two*U'
    let BV := RetainedHorizontalContourFold.queryRows J T X' zero U'
    let BW := RetainedHorizontalContourFold.weightRows K y h T X' zero U'
    let TV := RetainedHorizontalContourFold.queryRows J T X' U' zero
    let TW := RetainedHorizontalContourFold.weightRows K y h T X' U' zero
    let RV := windowQueries J T H U'
    let RW := windowWeights K y h T H U'
    let LV := RetainedLeftContourFold.queryRows J T X' U'
    let LW := RetainedLeftContourFold.weightRows K y h T X' U'
    let correction (V weights N : PTm n) := qsub (perRootFold Q V weights N)
      (qmul (radiusPoint two one) (rootContribution Q V weights N (length R)))
    let b := correction BV BW W
    let t := correction TV TW W
    let r := correction RV RW M
    let l := correction LV LW M
    let side := qmul (reciprocal (ap2 fullTurnName v z)) (qsub (qsub b t) l)
    let roots := residueFold K y h J S X U R
    let d := (two*h)*unit K
    Γ ⊢[PRAAx] distanceBounded (normalizeContour v z r) (qsub side (qsub roots (center y h)))
      (E*d+phaseBudget y h*D) (D*d) := by
  intro Q T X' U' W M BV BW TV TW RV RW LV LW correction b t r l side roots d
  let C := residueRow K y h J S X U (entry Q (length R))
  let phase := qmul twiceImaginary (piSample (v+num 3))
  have split := (corrected_table_edges (Γ := Γ) (v+num 3) K y h J S X U F H Q (length R)).eqTrans
    (qsub_congr (.eqRefl (signed b t r l)) (corrected_residue_split K y h J S X U F R (pole J) phase hF))
  have corrected : Γ ⊢[PRAAx] distanceBounded
      (qsub (signed b t r l) (qmul (qsub roots C) phase)) qzero E D :=
    distance_congr split (.eqRefl _) (.eqRefl _) (.eqRefl _) near
  have normalized : Γ ⊢[PRAAx] distanceBounded (normalizeContour v z r) (qsub side (qsub roots C)) E D :=
    normalize_contour_residue_formula v z b t r l (qsub roots C) E D hD (qsub_canonical _ _) corrected
  have hd : Γ ⊢[PRAAx] le one d :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ one) hh) (unit_positive K)
  have pc : Γ ⊢[PRAAx] distanceBounded C (center y h) (phaseBudget y h) d :=
    appended_pole_against_center K y h J S X U R hy hh hit
  have inner : Γ ⊢[PRAAx] distanceBounded (qsub roots C) (qsub roots (center y h)) (phaseBudget y h) d :=
    distance_congr (.eqRefl _) (.eqRefl _) (zero_add _) (.eqRefl _)
      (GaussianNamedDifference.difference_distance roots roots C (center y h) zero (phaseBudget y h) d hd
        (distance_refl_zero roots d hd) pc)
  have outer : Γ ⊢[PRAAx] distanceBounded (qsub side (qsub roots C)) (qsub side (qsub roots (center y h)))
      (phaseBudget y h) d :=
    distance_congr (.eqRefl _) (.eqRefl _) (zero_add _) (.eqRefl _)
      (GaussianNamedDifference.difference_distance side side (qsub roots C) (qsub roots (center y h))
        zero (phaseBudget y h) d hd (distance_refl_zero side d hd) inner)
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hD hd normalized outer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCenteredContour
