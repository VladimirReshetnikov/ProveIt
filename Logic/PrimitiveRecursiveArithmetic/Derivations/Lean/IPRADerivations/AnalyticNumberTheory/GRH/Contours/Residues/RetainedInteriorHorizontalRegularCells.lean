import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRegularCells
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourFold

/-! # The two original horizontal arrays and the stored regular quotient -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorHorizontalRegularCells

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (qmul evaluate canonical)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_congr)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalL1 (rawDen)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalReconstruction (evaluate_congr)
open RetainedHorizontalContourGeometry (point centered rowCount row_index_bounds)
open RetainedHorizontalContourKernel (kernel)
open RetainedExteriorPoleRectangleGeometry (horizontalStep horizontal_distance horizontal_displacement physical_query)
open RetainedInteriorRootSquare (strictInterior)
open RetainedInteriorRegularCells (storedRegular weighted_cell)
open RetainedRectangleResidueSampling (rootKernel)
open RetainedRectanglePhysicalBounds (point_radius)
open RetainedRectangleAntiderivative (upper_corner)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedKernelSyntheticRegular (sampleGuard)
open RetainedRightContourKernelError (phaseBudget)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem top_physical_corner (J x S U : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] point x S U zero ≐ point x S (two*U) U :=
  (physical_query J x S U zero hS).eqSymm.eqTrans
    ((qadd_congr (upper_corner J x S U hS).eqSymm (.eqRefl _)).eqTrans
      (physical_query J x S (two*U) U hS))

/-- The original lower or upper horizontal weight and query array at the
same literal mesh index compare to the primitive's positive horizontal
cell, with the top sign still applied by the surrounding signed fold. -/
theorem horizontal_cell (p K B y h J S₀ L₀ U₀ H R i S L U a b level j G E : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hL₀ : Γ ⊢[PRAAx] le S₀ (num 4*L₀))
    (hU₀ : Γ ⊢[PRAAx] le U₀ (S₀*H))
    (hi : Γ ⊢[PRAAx] strictInterior J S₀ L₀ U₀ (entry R i))
    (hr : Γ ⊢[PRAAx] canonical (entry R i))
    (hK : Γ ⊢[PRAAx] le (requiredClock p B (H+two) (rawDen (entry R i))) K)
    (hS : Γ ⊢[PRAAx] le one S) (hlo : Γ ⊢[PRAAx] le S (num 4*L)) (hhi : Γ ⊢[PRAAx] le L (two*S))
    (him : Γ ⊢[PRAAx] le (ad b a) (S*H)) (hj : Γ ⊢[PRAAx] lt j (rowCount S L))
    (hclock : Γ ⊢[PRAAx] le (requiredClock p B (H+two) S) K)
    (hG : Γ ⊢[PRAAx] le one G) (hE : Γ ⊢[PRAAx] le one E)
    (gap : Γ ⊢[PRAAx] lower (qsub (centered J (L+j) S a b) (entry R i)) G E)
    (move : Γ ⊢[PRAAx] point (L+j) S a b ≐ point (L+j) S level U) :
    let r := entry R i
    let W := RetainedHorizontalContourFold.weightRows K y h S L a b
    let V := RetainedHorizontalContourFold.queryRows J S L a b
    Γ ⊢[PRAAx] distanceBounded
      (qmul (qsub (entry W j) (qmul (horizontalStep S) (rootKernel K y h J r))) (reciprocal (qsub (entry V j) r)))
      (ap3 RetainedPolynomialContourCells.horizontalF (L+j) level (RetainedPolynomialContourCells.data
        (storedRegular p B H y h J r) S U)) (num 166*E*phaseBudget y h) (S*(G*unit p)) := by
  let x := L+j
  let r := entry R i
  let δ := horizontalStep S
  let C := storedRegular p B H y h J r
  have bounds := row_index_bounds S L j hhi hj
  have ux := le_of_lt bounds.andE₂
  have lx : Γ ⊢[PRAAx] le S (num 4*x) := le_trans hlo (mul_le_mul_left (num 4) bounds.andE₁)
  have xcap : Γ ⊢[PRAAx] le (x+S) ((H+num 3)*S) :=
    le_trans (add_le_add_right S ux)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right S (le_add_left (num 3) H)))
  have imcap : Γ ⊢[PRAAx] le (ad b a) ((H+num 3)*S) :=
    le_trans him (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right S (le_add_right H (num 3))))
  have zr : Γ ⊢[PRAAx] bounded (point x S a b) (H+two) one :=
    point_radius x S a b (H+two) hS (le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ ux him))
  have q : Γ ⊢[PRAAx] sampleGuard p K B (H+two) (H+num 3) x S a b :=
    .andI hS (.andI lx (.andI ux (.andI xcap (.andI imcap (.andI zr hclock)))))
  have hδ : Γ ⊢[PRAAx] bounded δ one S :=
    bound_congr (horizontal_displacement x S a b hS) (.eqRefl _) (.eqRefl _) (horizontal_distance x S a b hS)
  have d := weighted_cell p K B y h J S₀ L₀ U₀ H r x S a b δ G E hy hh hB hS₀ hL₀ hU₀ hi hr hK q hδ hG hE gap
  have w := RetainedHorizontalContourFold.weight_lookup K y h S L a b j hj
  have z := RetainedHorizontalContourFold.query_lookup J S L a b j hj
  have re : Γ ⊢[PRAAx] reciprocal (qsub (entry (RetainedHorizontalContourFold.queryRows J S L a b) j) r) ≐
      reciprocal (qsub (centered J x S a b) r) := by
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [z,.eqRefl r]
  have exactCell := qmul_congr (qsub_congr w (.eqRefl (qmul δ (rootKernel K y h J r)))) re
  have target := (qmul_congr (.eqRefl δ) (evaluate_congr (.eqRefl C) move)).eqTrans
    (RetainedPolynomialContourCells.horizontal_at x level C S U).eqSymm
  exact distance_congr exactCell.eqSymm target (.eqRefl _) (.eqRefl _) d

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorHorizontalRegularCells
