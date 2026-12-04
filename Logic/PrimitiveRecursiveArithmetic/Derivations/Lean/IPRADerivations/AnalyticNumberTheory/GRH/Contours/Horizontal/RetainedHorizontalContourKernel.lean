import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourKernelError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightPrecision

/-! # Primitive-recursive kernel samples on the horizontal sides -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourKernel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open RetainedHorizontalContourGeometry (point kernelDenominator kernel_denominator_lower)
open RetainedRightContourKernelError (phaseBudget)
open ComplexQuarticVariation (weight weightedPhase weight_bound)
open GaussianRationalHorner (qmul ofGaussian_represents positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded bounded_of_same_denominator)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_triangle_same distance_congr)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open ComplexLogarithmRemainder (code normSq normSq_code)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For (x/S≤2), use (N^3 N^{-(2-x/S)}) for the positive
power and the existing phase sampler for the imaginary power. -/
def powerSample (p N x S tpos tneg : PTm n) : PTm n :=
  natScale (pw N (num 3)) (weightedPhase p p (monus (two*S) x) S tneg tpos S N)

/-- The sampled smoothing kernel at an actual rational horizontal row. -/
def kernel (p y h x S tpos tneg : PTm n) : PTm n :=
  qmul (qsub (powerSample p (y+h) x S tpos tneg) (powerSample p y x S tpos tneg))
    (reciprocal (kernelDenominator h x S tpos tneg))

/-- The left-to-right weight at a horizontal cell. Negate the full
left-to-right sum for the upper edge's orientation. -/
def rowWeight (p y h x S tpos tneg : PTm n) : PTm n :=
  qmul (point one S zero zero) (kernel p y h x S tpos tneg)

ipra_subst powerSample [ComplexQuarticVariation.subst_weightedPhase,pw,two]
ipra_subst kernel
ipra_subst rowWeight

/-- Refining both root rounding and phase sampling costs at most four
dyadic units before paying the original cubic multiplier. -/
theorem power_later (p t N x S tpos tneg : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (powerSample t N x S tpos tneg) (powerSample p N x S tpos tneg)
      (num 4*pw N (num 3)) (unit p) := by
  let a := monus (two*S) x
  let A := pw N (num 3)
  let f := fun k s => weightedPhase k s a S tneg tpos S N
  have hweight := RawCharacterWeightPrecision.weighted_phase_later p t t a S tneg tpos S N hS hpt (.andI hN hS)
  have bound : Γ ⊢[PRAAx] bounded (weight p a S N) one one :=
    bounded_radius_mono _ _ _ _ _ (unit_positive p) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (rw_le p a S N))
      (weight_bound p a S N)
  have hphase : Γ ⊢[PRAAx] distanceBounded (f p t) (f p p) one (unit p) :=
    distance_congr (.eqRefl _) (.eqRefl _) (one_mul one) (.eqRefl _)
      (distance_mul_left_one (unit_positive p) bound (ComplexPhase.later_error p t N tneg tpos S hN hpt))
  have comb := distance_triangle_same (f t t) (f p t) (f p p) (num 3) one (unit p)
    (unit_positive p) hweight hphase
  exact distance_congr (natScale_as_product A (f t t)).eqSymm (natScale_as_product A (f p p)).eqSymm
    (by ipra_ring) (.eqRefl _)
    (distance_mul_left_one (unit_positive p) (GaussianNamedNaturalScale.natural_point_bound A) comb)

private theorem contour_step_bound (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (point one S zero zero) one S := by
  let A := code (ZT.ofNat (one : PTm n)) (⟨zero,zero⟩ : ZT n)
  have eq : Γ ⊢[PRAAx] normSq A ≐ one := by
    apply deriveNat
    dsimp only [A]
    rw [normSq_code,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    ring
  exact bounded_of_same_denominator hS (ofGaussian_represents A S hS)
    (le_congr eq.eqSymm (one_mul one).eqSymm (le_refl one))

/-- At fixed rational height, the two precision stages of the actual
horizontal row differ by at most
`4*(Y³+y³)*S²/(S*h*(tpos−tneg)²*2^p)`. -/
theorem row_weight_later (p t y h x S tpos tneg : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (ht : Γ ⊢[PRAAx] le one (ad tpos tneg))
    (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (rowWeight t y h x S tpos tneg) (rowWeight p y h x S tpos tneg)
      ((S*S)*(num 4*phaseBudget y h)) (S*((h*(ad tpos tneg*ad tpos tneg))*unit p)) := by
  let d := ad tpos tneg
  let B := h*(d*d)
  let D := kernelDenominator h x S tpos tneg
  let a := qsub (powerSample t (y+h) x S tpos tneg) (powerSample t y x S tpos tneg)
  let b := qsub (powerSample p (y+h) x S tpos tneg) (powerSample p y x S tpos tneg)
  have hY := le_trans hy (le_add_right y h)
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ hh (positive_product _ _ ht ht)
  have hU := unit_positive (Γ := Γ) p
  have diff : Γ ⊢[PRAAx] distanceBounded a b (num 4*phaseBudget y h) (unit p) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [phaseBudget]; ipra_ring) (.eqRefl _)
      (GaussianNamedDifference.difference_distance _ _ _ _ _ _ _ hU
        (power_later p t (y+h) x S tpos tneg hY hS hpt) (power_later p t y x S tpos tneg hy hS hpt))
  have inv : Γ ⊢[PRAAx] bounded (reciprocal D) (S*S) B :=
    GaussianRationalLowerBounds.inverse_bound _ _ _ hB (positive_product _ _ hS hS)
      (kernel_denominator_lower h x S tpos tneg hS)
  have kdist : Γ ⊢[PRAAx] distanceBounded (kernel t y h x S tpos tneg) (kernel p y h x S tpos tneg)
      ((S*S)*(num 4*phaseBudget y h)) (B*unit p) :=
    distance_congr (GaussianRationalPowerAlgebra.qmul_commutative (reciprocal D) a)
      (GaussianRationalPowerAlgebra.qmul_commutative (reciprocal D) b) (.eqRefl _) (.eqRefl _)
      (distance_mul_left hB hU inv diff)
  exact distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _)
    (distance_mul_left hS (positive_product _ _ hB hU) (contour_step_bound S hS) kdist)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourKernel
