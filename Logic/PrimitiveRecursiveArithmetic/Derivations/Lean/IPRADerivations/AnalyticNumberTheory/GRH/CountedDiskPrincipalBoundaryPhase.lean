import IPRADerivations.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryCoordinates

/-! On the literal unit-circle observations the phase's defining
imaginary coordinate has a height bound independent of the Taylor anchor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryPhase

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re normSq normSq_eval eval_re_code eval_im_code add)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative chart_readback coordinate_bound)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianDominantPairAlgebra (radiusNumerator radius_represents)
open GaussianRationalHorner (ofGaussian_represents qadd_represents)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded bounded_iff bounded_of_cleared)
open GaussianRationalReciprocal (bounded_negative)
open GaussianRootAlgebra (re_add im_add)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterNamedRationalPower (weightCoordinate)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem imaginary_norm_le (a tpos tneg : PTm n) :
    let V := radiusNumerator a
    let W := ComplexPhase.numerator tpos tneg
    Γ ⊢[PRAAx] le (normSq W) (normSq (add V W)) := by
  intro V W
  let T := add V W
  have e : Γ ⊢[PRAAx] normSq T ≐ a*a+normSq W := by
    apply deriveNat
    ipra_simps
    rw [normSq_eval (Γ := Γ) T, normSq_eval (Γ := Γ) W]
    simp only [T, re_add, im_add]
    dsimp only [V, W, radiusNumerator, ComplexPhase.numerator]
    rw [eval_re_code, eval_re_code, eval_im_code, eval_im_code]
    simp only [ZT.toZ, ZT.ofNat]
    ipra_simps
    ring
  exact le_congr (.eqRefl _) e.eqSymm (le_add_left _ _)

theorem phase_bound_from_coordinate (a E tpos tneg M : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] bounded (coordinate a E tpos tneg E) M one) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg E) M one := by
  let V := radiusNumerator a
  let W := ComplexPhase.numerator tpos tneg
  let T := add V W
  have hW := ofGaussian_represents (Γ := Γ) W E hE
  have hC := qadd_represents (weightCoordinate a E) (ordinate tpos tneg E) V W E
    hE (radius_represents a E hE) hW
  have h := (bounded_iff _ T E M one hE (le_refl one) hC).iffMp hc
  have small := le_trans (mul_le_mul_left (one*one) (imaginary_norm_le a tpos tneg)) h
  exact bounded_negative _ _ _ (le_refl one) (bounded_of_cleared _ _ _ _ _ hE (le_refl one) hW small)

theorem chart_phase_bound (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let z := chartPoint (vertexCenter J S H j) w
    let E := rawDen z
    Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient (imaginaryPositive z) (imaginaryNegative z) E) (H+num 4) one := by
  intro z E
  exact phase_bound_from_coordinate (realNumerator (anchor J) z) E (imaginaryPositive z)
    (imaginaryNegative z) (H+num 4) (chart_readback J S H j w hS hH hj hw).andE₁
    (coordinate_bound J S H j w hS hH hj hw)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryPhase
