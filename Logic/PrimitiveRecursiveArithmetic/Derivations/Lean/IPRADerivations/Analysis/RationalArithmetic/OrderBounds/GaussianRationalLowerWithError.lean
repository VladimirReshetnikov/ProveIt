import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-! Subtract an arbitrary rational error radius from a certified
Gaussian lower margin. -/

set_option autoImplicit false
set_option maxHeartbeats 110000

namespace LeanProofs.IPRA.Analysis.GaussianRationalLowerWithError

open_ipra
open GaussianRationalHorner (positive_product represents represents_rescale)
open ComplexLogarithmRemainder (normSq normSq_eval scale)
open GaussianRootAlgebra (sub re_scale im_scale re_sub im_sub)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower lower_from_representation lower_to_cleared)
open GaussianRationalMetric (bounded_to_cleared distanceBounded qsub qsub_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem weighted_square_triangle (r t x y : PTm n) :
    Γ ⊢[PRAAx] le (x*y*normSq r) ((x+y)*(y*normSq t+x*normSq (sub r t))) := by
  apply le_of_eq_add (d := normSq (sub (scale y t) (scale x (sub r t))))
  apply deriveNat
  ipra_simps
  simp only [normSq_eval,re_sub,im_sub,re_scale,im_scale]
  ring

/-- An actual error at most `y/d` spends only that part of the
reference lower margin `(x+y)/d`. -/
theorem lower_after_error (r t x y d : PTm n) (hy : Γ ⊢[PRAAx] le one y) (hd : Γ ⊢[PRAAx] le one d)
    (href : Γ ⊢[PRAAx] lower r (x+y) d) (herr : Γ ⊢[PRAAx] distanceBounded r t y d) :
    Γ ⊢[PRAAx] lower t x d := by
  let D := rawDen r*rawDen t
  let R := scale (rawDen t) (rawGaussian r)
  let T := scale (rawDen r) (rawGaussian t)
  let E := sub R T
  let C := y*(x+y)
  have hD := positive_product (rawDen r) (rawDen t) (raw_den_positive (Γ := Γ) r) (raw_den_positive t)
  have hR : Γ ⊢[PRAAx] represents r R D :=
    represents_rescale r (rawGaussian r) (rawDen r) (rawDen t) (raw_represents r)
  have hT : Γ ⊢[PRAAx] represents t T D :=
    GaussianRationalSyntheticDivision.rescale_to t (rawGaussian t) (rawDen t) (rawDen r)
      D (raw_represents t) (mul_comm _ _)
  have hC : Γ ⊢[PRAAx] le one C := positive_product y (x+y) hy (le_trans hy (le_add_left y x))
  have hlow : Γ ⊢[PRAAx] le ((x+y)*(x+y)*(D*D)) (d*d*normSq R) :=
    lower_to_cleared r R D (x+y) d hD hd hR href
  have hup := bounded_to_cleared (qsub r t) E D y d hD hd (qsub_represents _ _ _ _ _ hD hR hT) herr
  have htri := weighted_square_triangle (Γ := Γ) R T x y
  have clear : Γ ⊢[PRAAx] le (C*(x*x*(D*D))) (C*(d*d*normSq T)) := by
    dsimp only [C,E] at htri hlow hup ⊢
    ipra_le 𝔞(d*d)*sl htri + 𝔞(x*y)*sl hlow + 𝔞(x*(x+y))*sl hup
  exact lower_from_representation t T D x d hD hd hT (Common.mul_cancel_le hC clear)

end LeanProofs.IPRA.Analysis.GaussianRationalLowerWithError
