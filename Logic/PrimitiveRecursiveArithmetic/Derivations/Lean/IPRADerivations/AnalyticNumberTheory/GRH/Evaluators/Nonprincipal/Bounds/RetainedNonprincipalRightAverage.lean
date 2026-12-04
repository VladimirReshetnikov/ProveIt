import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedComputedMarkedResidual

/-!
# Isolating the computed right edge in the nonprincipal report

The computed signed residual is the exact difference between the right
sample and the combination of the other three edges and the residue
fold. Isolating it leaves the precision and both selected marks intact.
-/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalRightAverage

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul qadd_canonical qmul_canonical)
open GaussianRationalMetric (qsub qnegative distanceBounded qsub_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianReciprocalHorner (qadd_commutative qsub_add_cancel)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianReconstructionRoots (difference_chain)
open RetainedSelectedSignedContour (horizontalSample)
open RetainedRightContourIntegration (quotientSample)
open RetainedSignedGaussianResidual (residues value)
open CharacterPiObservation (piSample)
open CharacterMachinPhaseAlgebra (twiceImaginary)

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count)
open GaussianRootSchedule (binaryLength)
open NonprincipalExponentTaylorSplit (roots)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalMarkedResidual (marked_report_residual)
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
open RetainedScheduledOccurrenceContour (kernelPrecision scaleFactor sampleClock)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedUniformRootPhaseCaps (capOfRoots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The value assigned to the upward right edge by the other three
oriented edges and the stored residue sum. -/
def rightTarget (r p y h q ordinal J k S L U : PTm n) : PTm n :=
  let bottom := horizontalSample p y h q ordinal J k S L zero U
  let top := horizontalSample p y h q ordinal J k S L U zero
  let left := RetainedLeftContourFold.quotientSample p y h q ordinal J k S L U
  let residue := qmul (residues p y h q ordinal J k S L U) (qmul twiceImaginary (piSample r))
  qsub (qadd residue left) (qsub bottom top)

private theorem signed_difference
    (right left horizontal residue : PTm n)
    (horiz : Γ ⊢[PRAAx] GaussianRationalHorner.canonical horizontal)
    (res : Γ ⊢[PRAAx] GaussianRationalHorner.canonical residue) :
    Γ ⊢[PRAAx] qsub right (qsub (qadd residue left) horizontal) ≐
      qsub (qsub (qadd horizontal right) left) residue := by
  let target := qsub (qadd residue left) horizontal
  have back : Γ ⊢[PRAAx] qadd target horizontal ≐ qadd residue left :=
    (qadd_congr (.eqRefl _) (qsub_zero_right horizontal horiz).eqSymm).eqTrans
      ((difference_chain (qadd residue left) horizontal qzero).eqTrans
        (qsub_zero_right _ (qadd_canonical _ _)))
  have common := (sum_difference_cancel_right right target horizontal).eqSymm.eqTrans
    (qsub_congr (qadd_commutative right horizontal) back)
  have removeLeft := (sum_difference_cancel_right (qadd horizontal right) (qadd residue left)
    (qnegative left)).eqSymm.eqTrans
      (qsub_congr (.eqRefl _) (qsub_add_cancel residue left res))
  exact common.eqTrans removeLeft

/-- The exact signed residual is the right sample minus its target. -/
theorem right_difference (r p y h q ordinal J k H S L U : PTm n) :
    Γ ⊢[PRAAx] qsub (quotientSample p y h q ordinal J k S H U)
      (rightTarget r p y h q ordinal J k S L U) ≐ value r p y h q ordinal J k H S L U := by
  apply signed_difference
  · exact qsub_canonical _ _
  · exact qmul_canonical _ _

/-- Transferring the computed residual to the exact right edge costs no
extra unit of the report precision. -/
theorem right_sample_distance (r p y h q ordinal J k H S L U B D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (residual : Γ ⊢[PRAAx] distanceBounded (value r p y h q ordinal J k H S L U) qzero B D) :
    Γ ⊢[PRAAx] distanceBounded (quotientSample p y h q ordinal J k S H U)
      (rightTarget r p y h q ordinal J k S L U) B D :=
  GaussianRationalReciprocal.bound_congr (right_difference r p y h q ordinal J k H S L U).eqSymm
    (.eqRefl _) (.eqRefl _) ((GaussianReconstructionRoots.distance_zero_iff _ _ _ hD).iffMp residual)

/-- A same-precision comparison with the right edge can be carried
through the computed contour with exactly the residual error added. -/
theorem right_target_comparison (r p y h q ordinal J k H S L U X B E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (residual : Γ ⊢[PRAAx] distanceBounded (value r p y h q ordinal J k H S L U) qzero E D)
    (compare : Γ ⊢[PRAAx] distanceBounded X (quotientSample p y h q ordinal J k S H U) B D) :
    Γ ⊢[PRAAx] distanceBounded X (rightTarget r p y h q ordinal J k S L U) (B+E) D :=
  GaussianRationalDistanceOrder.distance_triangle_same _ _ _ _ _ _ hD compare
    (right_sample_distance r p y h q ordinal J k H S L U E D hD residual)

/-- At the actual computed report marks, the right sample differs
from the residue and other edge combination by at most the original
tolerance. The two mark certificates are carried through unchanged. -/
theorem computed_right_sample_distance (y h q ordinal J k H D : PTm n)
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
      distanceBounded (quotientSample K y h q ordinal J k (A*S) H (A*U))
        (rightTarget (clock C V+num 3) K y h q ordinal J k (A*S) (A*L) (A*U)) one D := by
  intro O R N M leftScore pTop pBot leftData leftBudget a aTop aBot b S L U E B C V W p A K
  have checked := RetainedComputedMarkedResidual.computed_report_residual y h q ordinal J k H D
    hy hh hq ho hJ hWin hH hk hD
  exact .andI checked.andE₁ (.andI checked.andE₂.andE₁ (.andI checked.andE₂.andE₂.andE₁
    (.andI checked.andE₂.andE₂.andE₂.andE₁
      (right_sample_distance (clock C V+num 3) K y h q ordinal J k H (A*S) (A*L) (A*U)
        one D hD checked.andE₂.andE₂.andE₂.andE₂))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalRightAverage
