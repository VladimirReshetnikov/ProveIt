import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourKernel

/-! # Object precision for the report kernel from a positive real abscissa -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRealKernelPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul ofGaussian_represents positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_from_representation lower_congr product_lower inverse_bound)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalDistanceOrder (distance_congr)
open ComplexLogarithmRemainder (code normSq normSq_eval eval_re_code eval_im_code)
open RetainedHorizontalContourGeometry (point kernelDenominator)
open RetainedHorizontalContourKernel (kernel powerSample power_later)
open RetainedRightContourKernelError (phaseBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem point_real_lower (x S a b A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hB : Γ ⊢[PRAAx] le one B)
    (hg : Γ ⊢[PRAAx] le (A*S) (B*x)) :
    Γ ⊢[PRAAx] lower (point x S a b) A B := by
  let X := code (ZT.ofNat x) (⟨a,b⟩ : ZT n)
  let Y := code (ZT.ofNat zero) (⟨a,b⟩ : ZT n)
  have eq : Γ ⊢[PRAAx] x*x+normSq Y ≐ normSq X := by
    have hX := normSq_eval (Γ := Γ) X
    have hY := normSq_eval (Γ := Γ) Y
    apply deriveNat
    ipra_simps
    rw [hX,hY]
    simp only [X,Y,eval_re_code,eval_im_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  have hx : Γ ⊢[PRAAx] le (x*x) (normSq X) :=
    le_congr (.eqRefl _) eq (le_add_right _ _)
  have hsq : Γ ⊢[PRAAx] le ((A*S)*(A*S)) ((B*x)*(B*x)) :=
    le_trans (mul_le_mul_right _ hg) (mul_le_mul_left _ hg)
  exact lower_from_representation _ X S A B hS hB (ofGaussian_represents _ _ hS)
    (le_congr (by ipra_ring) (.eqRefl _)
      (le_trans hsq (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (B*B) hx))))

/-- The actual kernel denominator has norm at least one quarter
at every height if its real abscissa is at least one quarter. -/
theorem kernel_denominator_real_lower (h x S a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le S (num 4*x)) :
    Γ ⊢[PRAAx] lower (kernelDenominator h x S a b) one (num 4) := by
  have h₀ := point_real_lower h one zero zero one one (le_refl one) (le_refl one)
    (le_congr (one_mul _).eqSymm (one_mul _).eqSymm hh)
  have h₁ := point_real_lower x S a b one (num 4) hS (Common.one_le_succ (num 3))
    (le_congr (one_mul _).eqSymm (.eqRefl _) hx)
  have h₂ := point_real_lower (x+S) S a b one one hS (le_refl one)
    (le_congr (one_mul _).eqSymm (one_mul _).eqSymm (le_add_left _ _))
  have hpair := product_lower _ _ _ _ _ _ (le_refl one) (Common.one_le_succ (num 3)) h₀ h₁
  have pair := lower_congr (.eqRefl _) (one_mul _) (one_mul _) hpair
  have hprod := product_lower _ _ _ _ _ _ (Common.one_le_succ (num 3)) (le_refl one) pair h₂
  exact lower_congr (.eqRefl _) (one_mul _) (Common.mul_one_right _) hprod

/-- The inverse of the actual positive-real-part kernel denominator
has norm at most four, including at signed height zero. -/
theorem kernel_inverse_bound (h x S a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le S (num 4*x)) :
    Γ ⊢[PRAAx] bounded (reciprocal (kernelDenominator h x S a b)) (num 4) one :=
  inverse_bound _ _ _ (le_refl _) (Common.one_le_succ (num 3)) (kernel_denominator_real_lower h x S a b hh hS hx)

/-- Error numerator for the same kernel sample at two phase clocks. -/
def precisionNumerator (y h : PTm n) : PTm n := num 16*phaseBudget y h

ipra_subst precisionNumerator [RetainedRightContourKernelError.subst_phaseBudget]

theorem kernel_later (p t y h x S a b : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le S (num 4*x))
    (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (kernel t y h x S a b) (kernel p y h x S a b)
      (precisionNumerator y h) (unit p) := by
  let D := reciprocal (kernelDenominator h x S a b)
  let v := fun r => qsub (powerSample r (y+h) x S a b) (powerSample r y x S a b)
  have hY := le_trans hy (le_add_right y h)
  have hU := unit_positive (Γ := Γ) p
  have diff : Γ ⊢[PRAAx] distanceBounded (v t) (v p) (num 4*phaseBudget y h) (unit p) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [phaseBudget]; ipra_ring) (.eqRefl _)
      (GaussianNamedDifference.difference_distance _ _ _ _ _ _ _ hU
        (power_later p t (y+h) x S a b hY hS hpt) (power_later p t y x S a b hy hS hpt))
  exact distance_congr (GaussianRationalPowerAlgebra.qmul_commutative D (v t))
    (GaussianRationalPowerAlgebra.qmul_commutative D (v p))
    (by dsimp only [precisionNumerator]; ipra_ring) (one_mul _)
    (distance_mul_left (le_refl one) hU (kernel_inverse_bound h x S a b hh hS hx) diff)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRealKernelPrecision
