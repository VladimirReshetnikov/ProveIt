import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorReciprocalBuffer
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelSyntheticRegular

/-! # The original exterior weighted pole against a fixed coefficient buffer -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorWeightedBuffer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalSyntheticDivision (qmul_congr canonicalCoefficients)
open GaussianRationalReconstruction (evaluate_congr)
open GaussianRationalPolynomialProduct (product product_length product_canonical product_evaluation)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianReconstructionRoots (norm_from_distance)
open GaussianNameArithmetic (product_distance)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalL1 (rawDen raw_den_positive)
open RetainedHorizontalContourGeometry (point centered)
open RetainedHorizontalContourKernel (kernel)
open RetainedPoleMeshTranslation (Rotation)
open RetainedRotatedPolePrimitive (imageGuard)
open RetainedHalfPlanePoleDisk (contractionNumerator contraction_num_positive)
open RetainedKernelSyntheticRegular (sampleGuard)
open RetainedKernelDividedDifference (numerator)
open RetainedKernelPolynomialBuffer (degree buffer_length kernel_against_buffer)
open RetainedExteriorReciprocalBuffer (original_pole_against_buffer original_pole_bounded)
open RetainedRealKernelPrecision (kernel_inverse_bound)
open RetainedLeftContourPowerMesh (kernel_numerator_bound)
open RetainedRightContourKernelError (phaseBudget)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reciprocalDegree (p C Q : PTm n) : PTm n := Q*contractionNumerator C Q*unit p

def weightedDegree (p B H C Q : PTm n) : PTm n :=
  reciprocalDegree p C Q+degree p B (H+two) (H+num 3)

def buffer (o : Rotation) (p B H C Q J r y h : PTm n) : PTm n :=
  product (RetainedExteriorReciprocalBuffer.buffer o C Q (reciprocalDegree p C Q) J r)
    (RetainedKernelPolynomialBuffer.buffer p B (H+two) (H+num 3) y h)
    (reciprocalDegree p C Q) (degree p B (H+two) (H+num 3))

def cost (Q y h : PTm n) : PTm n := num 12*phaseBudget y h+(two*Q)*(num 83*phaseBudget y h)

theorem weighted_length (o : Rotation) (p B H C Q J r y h : PTm n) :
    Γ ⊢[PRAAx] length (buffer o p B H C Q J r y h) ≐ succ (weightedDegree p B H C Q) :=
  product_length _ _ _ _

theorem weighted_canonical (o : Rotation) (p B H C Q J r y h : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (buffer o p B H C Q J r y h) :=
  product_canonical _ _ _ _

private theorem kernel_bounded (K y h x S a b : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le S (num 4*x)) :
    Γ ⊢[PRAAx] bounded (kernel K y h x S a b) (num 12*phaseBudget y h) one :=
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (bounded_product_one_left (le_refl one) (kernel_numerator_bound K y h x S a b hy hS)
      (kernel_inverse_bound h x S a b hh hS hx))

private theorem reciprocal_paid (o : Rotation) (p C Q J t U r x j : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ht : Γ ⊢[PRAAx] le one t)
    (g : Γ ⊢[PRAAx] imageGuard o C Q J t U r x j) :
    let S := t*rawDen r
    Γ ⊢[PRAAx] distanceBounded (reciprocal (qsub (centered J x S j U) r))
      (evaluate (RetainedExteriorReciprocalBuffer.buffer o C Q (reciprocalDegree p C Q) J r)
        (point x S j U)) one (unit p) := by
  let B := contractionNumerator C Q
  let N := reciprocalDegree p C Q
  have hD := le_trans (contraction_num_positive C Q hQ) (le_add_right B N)
  exact distance_radius_mono _ _ _ _ _ _ hD (unit_positive p)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_add_left N B))
    (original_pole_against_buffer o C Q N J t U r x j hQ ht g)

/-- At the literal aligned query, multiply the original strip kernel
and rotated inverse approximations before applying the same differential.
The fixed polynomial does not use the final kernel sample clock. -/
theorem weighted_cell (o : Rotation) (p K B H C Q y h J t U r x j A B₀ δ : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hB : Γ ⊢[PRAAx] le (y+h) (unit B)) (hQ : Γ ⊢[PRAAx] le one Q) (ht : Γ ⊢[PRAAx] le one t)
    (g : Γ ⊢[PRAAx] imageGuard o C Q J t U r x j)
    (k : Γ ⊢[PRAAx] sampleGuard p K B (H+two) (H+num 3) x (t*rawDen r) A B₀)
    (move : Γ ⊢[PRAAx] point x (t*rawDen r) A B₀ ≐ point x (t*rawDen r) j U)
    (hδ : Γ ⊢[PRAAx] bounded δ one (t*rawDen r)) :
    let S := t*rawDen r
    Γ ⊢[PRAAx] distanceBounded
      (qmul (qmul δ (kernel K y h x S A B₀)) (reciprocal (qsub (centered J x S j U) r)))
      (qmul δ (evaluate (buffer o p B H C Q J r y h) (point x S j U))) (cost Q y h) (S*unit p) := by
  let S := t*rawDen r
  let z := point x S j U
  let a := reciprocal (qsub (centered J x S j U) r)
  let b := evaluate (RetainedExteriorReciprocalBuffer.buffer o C Q (reciprocalDegree p C Q) J r) z
  let u := kernel K y h x S A B₀
  let v := evaluate (RetainedKernelPolynomialBuffer.buffer p B (H+two) (H+num 3) y h) z
  have hS := k.andE₁
  have hP := unit_positive (Γ := Γ) p
  have a₀ := original_pole_bounded o C Q J t U r x j hQ ht g
  have a₁ := reciprocal_paid o p C Q J t U r x j hQ ht g
  have rough := norm_from_distance b a one (unit p) Q one hP (le_refl one)
    (distance_symmetric _ _ _ _ hP a₁) a₀
  have b₀ : Γ ⊢[PRAAx] bounded b (two*Q) one :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ hP (le_refl one)) (le_refl one)
      (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (Q*unit p) (positive_product _ _ hQ hP))) rough
  have u₀ := kernel_bounded K y h x S A B₀ hy hh hS k.andE₂.andE₁
  have rawKernel := kernel_against_buffer p K B (H+two) (H+num 3) y h x S A B₀ hy hh hB hS
    k.andE₂.andE₁ k.andE₂.andE₂.andE₁ k.andE₂.andE₂.andE₂.andE₁ k.andE₂.andE₂.andE₂.andE₂.andE₁
    k.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ k.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have u₁ := distance_congr (.eqRefl _) (evaluate_congr (.eqRefl _) move) (.eqRefl _) (.eqRefl _) rawKernel
  have bare : Γ ⊢[PRAAx] distanceBounded (qmul a u) (qmul b v) (cost Q y h) (unit p) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by dsimp [cost]; ipra_ring) (.eqRefl _)
      (product_distance a b u v one _ _ _ _ hP a₁ u₁ u₀ b₀)
  have productValue : Γ ⊢[PRAAx] evaluate (buffer o p B H C Q J r y h) z ≐ qmul b v :=
    product_evaluation _ _ _ _ z (RetainedExteriorReciprocalBuffer.buffer_length _ _ _ _ _ _)
      (buffer_length _ _ _ _ _ _)
  exact distance_congr
    ((qmul_congr (.eqRefl _) (qmul_commutative a u)).eqTrans ((qmul_associative δ u a).eqSymm))
    (qmul_congr (.eqRefl _) productValue.eqSymm) (one_mul _) (.eqRefl _)
    (distance_mul_left hS hP hδ bare)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorWeightedBuffer
