import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorKernelCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedPolynomialContourCells
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourFold

/-! # Synthetic polynomial comparison for the actual regular mesh cells -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRegularCells

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qmul qadd canonical evaluate)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr)
open GaussianRationalSyntheticDivision (quotient qmul_congr qsub_congr)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalRoundedPower (multiplication_difference distance_mul_left)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open RetainedHorizontalContourGeometry (point centered)
open RetainedHorizontalContourKernel (kernel)
open RetainedExteriorPoleRectangleGeometry (physical_query vertical_distance vertical_displacement)
open RetainedInteriorRootSquare (strictInterior imagPositive imagNegative)
open RetainedInteriorKernelCoordinates (rootAbscissa root_kernel_at centered_root_coordinates sample_guard)
open RetainedRectangleResidueSampling (rootKernel)
open RetainedRectanglePhysicalBounds (box_radius ordinate_cap)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedKernelPolynomialBuffer (buffer degree)
open RetainedKernelSyntheticRegular (sampleGuard kernel_regular_against_quotient)
open RetainedRightContourRootSum (contourStep)
open RetainedRightContourKernelError (phaseBudget)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rootPoint (J r : PTm n) : PTm n :=
  point (rootAbscissa J r) (rawDen r) (imagPositive r) (imagNegative r)

def storedRegular (p B H y h J r : PTm n) : PTm n :=
  quotient (buffer p B (H+two) (H+num 3) y h) (rootPoint J r)
    (degree p B (H+two) (H+num 3))

/-- Transport the actual centered query gap to the physical kernel
coordinates. The mesh and root denominators can differ. -/
theorem physical_gap (J S₀ L₀ U₀ r x S a b : PTm n)
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] strictInterior J S₀ L₀ U₀ r) (hr : Γ ⊢[PRAAx] canonical r) :
    Γ ⊢[PRAAx] qsub (centered J x S a b) r ≐ qsub (point x S a b) (rootPoint J r) := by
  let z := centered J x S a b
  let w := centered J (rootAbscissa J r) (rawDen r) (imagPositive r) (imagNegative r)
  let c := naturalPoint (anchor J)
  exact (qsub_congr (.eqRefl z) (centered_root_coordinates J S₀ L₀ U₀ r hS₀ hi hr).eqSymm).eqTrans
    ((sum_difference_cancel_right z w c).eqSymm.eqTrans
      (qsub_congr (physical_query J x S a b hS)
        (physical_query J (rootAbscissa J r) (rawDen r) (imagPositive r) (imagNegative r) (raw_den_positive r))))

/-- The mesh differential is applied after the actual kernel's regular
quotient, with no extra loss beyond its exact radius. -/
theorem weighted_cell (p K B y h J S₀ L₀ U₀ H r x S a b δ G E : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hL₀ : Γ ⊢[PRAAx] le S₀ (num 4*L₀))
    (hU₀ : Γ ⊢[PRAAx] le U₀ (S₀*H))
    (hi : Γ ⊢[PRAAx] strictInterior J S₀ L₀ U₀ r) (hr : Γ ⊢[PRAAx] canonical r)
    (hK : Γ ⊢[PRAAx] le (requiredClock p B (H+two) (rawDen r)) K)
    (hq : Γ ⊢[PRAAx] sampleGuard p K B (H+two) (H+num 3) x S a b)
    (hδ : Γ ⊢[PRAAx] bounded δ one S)
    (hG : Γ ⊢[PRAAx] le one G) (hE : Γ ⊢[PRAAx] le one E)
    (gap : Γ ⊢[PRAAx] lower (qsub (centered J x S a b) r) G E) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (qsub (qmul δ (kernel K y h x S a b)) (qmul δ (rootKernel K y h J r)))
        (reciprocal (qsub (centered J x S a b) r)))
      (qmul δ (evaluate (storedRegular p B H y h J r) (point x S a b)))
      (num 166*E*phaseBudget y h) (S*(G*unit p)) := by
  let z := point x S a b
  let w := rootPoint J r
  let d := qsub z w
  let g := reciprocal d
  let c := rootKernel K y h J r
  let v := kernel K y h (rootAbscissa J r) (rawDen r) (imagPositive r) (imagNegative r)
  let f := kernel K y h x S a b
  have hS := hq.andE₁
  have diff := physical_gap J S₀ L₀ U₀ r x S a b hS₀ hS hi hr
  have lo := lower_congr diff (.eqRefl _) (.eqRefl _) gap
  have root := sample_guard p K B J S₀ L₀ U₀ H r hS₀ hL₀ hU₀ hi hK
  have bare := kernel_regular_against_quotient p K B (H+two) (H+num 3) y h x S a b (rootAbscissa J r)
    (rawDen r) (imagPositive r) (imagNegative r) G E hy hh hB hq root hG hE lo
  have recip : Γ ⊢[PRAAx] reciprocal (qsub (centered J x S a b) r) ≐ g := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [diff]
  have algebra : Γ ⊢[PRAAx] qmul (qsub (qmul δ f) (qmul δ c))
      (reciprocal (qsub (centered J x S a b) r)) ≐ qmul δ (qmul (qsub f v) g) :=
    (qmul_congr ((multiplication_difference δ f c).eqTrans
      (qmul_congr (.eqRefl _) (qsub_congr (.eqRefl _) (root_kernel_at K y h J r)))) recip).eqTrans
      (qmul_associative δ (qsub f v) g)
  exact distance_congr algebra.eqSymm (.eqRefl _) (one_mul _) (.eqRefl _)
    (distance_mul_left hS (GaussianRationalHorner.positive_product _ _ hG (unit_positive p)) hδ bare)

/-- The actual original left query and weight arrays feed the same
object inequality, with a signed upward differential at the same row. -/
theorem left_cell (p K B y h J S₀ L₀ U₀ H R i S L U j G E : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hL₀ : Γ ⊢[PRAAx] le S₀ (num 4*L₀))
    (hU₀ : Γ ⊢[PRAAx] le U₀ (S₀*H))
    (hi : Γ ⊢[PRAAx] strictInterior J S₀ L₀ U₀ (entry R i))
    (hr : Γ ⊢[PRAAx] canonical (entry R i))
    (hK : Γ ⊢[PRAAx] le (requiredClock p B (H+two) (rawDen (entry R i))) K)
    (hS : Γ ⊢[PRAAx] le one S) (hlo : Γ ⊢[PRAAx] le S (num 4*L)) (hhi : Γ ⊢[PRAAx] le L (two*S))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hj : Γ ⊢[PRAAx] lt j (two*U))
    (hclock : Γ ⊢[PRAAx] le (requiredClock p B (H+two) S) K)
    (hG : Γ ⊢[PRAAx] le one G) (hE : Γ ⊢[PRAAx] le one E)
    (gap : Γ ⊢[PRAAx] lower (qsub (centered J L S j U) (entry R i)) G E) :
    let r := entry R i
    let W := RetainedLeftContourFold.weightRows K y h S L U
    let V := RetainedLeftContourFold.queryRows J S L U
    Γ ⊢[PRAAx] distanceBounded
      (qmul (qsub (entry W j) (qmul (contourStep S) (rootKernel K y h J r))) (reciprocal (qsub (entry V j) r)))
      (ap3 RetainedPolynomialContourCells.verticalF j L (RetainedPolynomialContourCells.data
        (storedRegular p B H y h J r) S U)) (num 166*E*phaseBudget y h) (S*(G*unit p)) := by
  let r := entry R i
  let δ := contourStep S
  have xcap : Γ ⊢[PRAAx] le (L+S) ((H+num 3)*S) :=
    le_trans (add_le_add_right S hhi)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right S (le_add_left (num 3) H)))
  have imcap := le_trans (ordinate_cap j U (le_of_lt hj))
    (le_trans hU (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right S (le_add_right H (num 3)))))
  have q : Γ ⊢[PRAAx] sampleGuard p K B (H+two) (H+num 3) L S j U :=
    .andI hS (.andI hlo (.andI hhi (.andI xcap (.andI imcap
      (.andI (box_radius L S j U H hS hhi (le_of_lt hj) hU) hclock)))))
  have hδ : Γ ⊢[PRAAx] bounded δ one S :=
    bound_congr (vertical_displacement L S j U hS) (.eqRefl _) (.eqRefl _) (vertical_distance L S j U hS)
  have d := weighted_cell p K B y h J S₀ L₀ U₀ H r L S j U δ G E hy hh hB hS₀ hL₀ hU₀ hi hr hK q hδ hG hE gap
  have w := RetainedLeftContourFold.weight_lookup K y h S L U j hj
  have z := RetainedLeftContourFold.query_lookup J S L U j hj
  have re : Γ ⊢[PRAAx] reciprocal (qsub (entry (RetainedLeftContourFold.queryRows J S L U) j) r) ≐
      reciprocal (qsub (centered J L S j U) r) := by
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [z,.eqRefl r]
  have exactCell := qmul_congr (qsub_congr w (.eqRefl (qmul δ (rootKernel K y h J r)))) re
  exact distance_congr exactCell.eqSymm (RetainedPolynomialContourCells.vertical_at L j (storedRegular p B H y h J r) S U).eqSymm
    (.eqRefl _) (.eqRefl _) d

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRegularCells
