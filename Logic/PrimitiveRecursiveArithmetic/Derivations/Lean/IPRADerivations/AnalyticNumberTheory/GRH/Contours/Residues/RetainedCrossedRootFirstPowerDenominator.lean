import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealKernelPrecision
import IPRADerivations.Analysis.Inequalities.Weighted.WeightedCauchySchwarz

/-! The shifted pole factor pays the first-power residue estimate on the original contour. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootFirstPowerDenominator

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (code normSq normSq_code)
open GaussianRationalHorner (ofGaussian_represents positive_product)
open GaussianRationalLowerBounds (lower lower_from_representation product_lower)
open RetainedHorizontalContourGeometry (point kernelDenominator)
open RetainedRealKernelPrecision (point_real_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem shifted_numerator_square (x d v : PTm n) (hx : Γ ⊢[PRAAx] le d (num 4*x)) :
    Γ ⊢[PRAAx] le ((num 120*d+num 81*v)*(num 120*d+num 81*v))
      ((num 128*num 128)*((x+d)*(x+d)+v*v)) := by
  have cross : Γ ⊢[PRAAx] le (two*(d*v)) (d*d+v*v) :=
    WeightedCauchySchwarz.amgm2 (le_of_eq_add (d := zero) (by ipra_ring))
  have cap : Γ ⊢[PRAAx] le ((num 120*d+num 81*v)*(num 120*d+num 81*v)) (num 25600*(d*d)+num 16384*(v*v)) := by
    have mid : Γ ⊢[PRAAx] le ((num 120*d+num 81*v)*(num 120*d+num 81*v)) (num 24120*(d*d)+num 16281*(v*v)) :=
      le_congr (by ipra_ring) (by ipra_ring)
        (add_le_add_left (num 14400*(d*d)+num 6561*(v*v)) (mul_le_mul_left (num 9720) cross))
    refine le_trans mid ?_
    exact le_of_eq_add (d := num 1480*(d*d)+num 103*(v*v)) (by ipra_ring)
  have shift : Γ ⊢[PRAAx] le (num 5*d) (num 4*(x+d)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (num 4*d) hx)
  exact le_trans cap (le_congr (by ipra_ring) (by ipra_ring)
    (add_le_add_right (num 16384*(v*v)) (mul_le_mul_left (num 1024) (Common.mul_le_mul shift shift))))

/-- The exact shifted factor pays both the real radial coefficient and the
ordinate coefficient jointly, at every signed rational ordinate. -/
theorem shifted_point_lower (x d a b : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hx : Γ ⊢[PRAAx] le d (num 4*x)) :
    Γ ⊢[PRAAx] lower (point (x+d) d a b) (num 120*d+num 81*ad a b) (num 128*d) := by
  let v := ad a b
  let z := code (ZT.ofNat (x+d)) (⟨a,b⟩ : ZT n)
  let K := num 120*d+num 81*v
  let W := num 128*d
  have hW := positive_product _ _ (Common.one_le_succ (num 127)) hd
  have read : Γ ⊢[PRAAx] normSq z ≐ (x+d)*(x+d)+v*v := by
    have h := sq_nat (Γ := Γ) (⟨a,b⟩ : ZT n)
    rw [ZT.toZ_sq] at h
    apply deriveNat
    dsimp only [z,v]
    rw [normSq_code,h,ZT.toZ_ofNat]
    ipra_simps
    ring
  have scaled := mul_le_mul_right (d*d) (shifted_numerator_square x d v hx)
  refine lower_from_representation _ z d K W hd hW (ofGaussian_represents _ _ hd) ?_
  exact le_congr (.eqRefl _)
    ((by dsimp only [W]; ipra_ring : Γ ⊢[PRAAx] ((num 128*num 128)*((x+d)*(x+d)+v*v))*(d*d) ≐
      (W*W)*((x+d)*(x+d)+v*v)).eqTrans (congrMul (.eqRefl _) read.eqSymm)) scaled

/-- Combine the joint shifted-factor estimate with either original
unshifted factor lower bound, such as the real margin or the signed bin index. -/
theorem kernel_denominator_first_power (h x d a b A B : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hB : Γ ⊢[PRAAx] le one B) (hx : Γ ⊢[PRAAx] le d (num 4*x))
    (base : Γ ⊢[PRAAx] lower (point x d a b) A B) :
    Γ ⊢[PRAAx] lower (kernelDenominator h x d a b)
      ((h*A)*(num 120*d+num 81*ad a b)) (B*(num 128*d)) := by
  have hh : Γ ⊢[PRAAx] lower (point h one zero zero) h one :=
    point_real_lower h one zero zero h one (le_refl one) (le_refl one)
      (le_of_eq_add (d := zero) (by ipra_ring))
  have pair := product_lower _ _ _ _ _ _ (le_refl one) hB hh base
  have combined := product_lower _ _ _ _ _ _ (positive_product _ _ (le_refl one) hB)
    (positive_product _ _ (Common.one_le_succ (num 127)) hd) pair (shifted_point_lower x d a b hd hx)
  exact GaussianRationalLowerBounds.lower_congr (.eqRefl _) (.eqRefl _)
    (congrMul (one_mul _) (.eqRefl _)) combined

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootFirstPowerDenominator
