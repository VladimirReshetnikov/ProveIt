import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-!
# Lower bounds after a relative perturbation

If the norm of the reference is at least (A/B) and the error is at most
(kA/((k+1)B)), the actual Gaussian rational has norm at least
(A/((k+1)B)). The cleared argument uses the nonnegative square of
(kt-(r-t)), so the comparison is in iPRA.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalWeightedApartness

open_ipra
open ComplexLogarithmRemainder (normSq normSq_eval scale)
open GaussianRootAlgebra (sub re_sub im_sub re_scale im_scale)
open GaussianRationalHorner (positive_product represents represents_rescale)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower lower_from_representation lower_to_cleared)
open GaussianRationalMetric (bounded_to_cleared distanceBounded qsub qsub_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The weighted squared triangle bound for exact Gaussian integer codes. -/
theorem weighted_square_triangle (r t k : PTm n) :
    Γ ⊢[PRAAx] le (k*normSq r) ((k*succ k)*normSq t+succ k*normSq (sub r t)) := by
  apply le_of_eq_add (d := normSq (sub (scale k t) (sub r t)))
  apply deriveNat
  ipra_simps
  simp only [normSq_eval, re_sub, im_sub, re_scale, im_scale]
  ring

/-- Retain the remaining fraction of the reference norm at the actual sample. -/
theorem lower_after_relative_error (r t A B k : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hk : Γ ⊢[PRAAx] le one k)
    (hr : Γ ⊢[PRAAx] lower r A B)
    (herr : Γ ⊢[PRAAx] distanceBounded r t (k*A) (succ k*B)) :
    Γ ⊢[PRAAx] lower t A (succ k*B) := by
  let D := rawDen r*rawDen t
  let R := scale (rawDen t) (rawGaussian r)
  let T := scale (rawDen r) (rawGaussian t)
  let E := sub R T
  let H := succ k*B
  let V := H*H
  let L := (A*A)*(D*D)
  let C := k*succ k
  have hk' : Γ ⊢[PRAAx] le one (succ k) := zero_lt_succ k
  have hH := positive_product (succ k) B hk' hB
  have hC := positive_product k (succ k) hk hk'
  have hD := positive_product (rawDen r) (rawDen t) (raw_den_positive (Γ := Γ) r) (raw_den_positive t)
  have hR : Γ ⊢[PRAAx] represents r R D :=
    represents_rescale r (rawGaussian r) (rawDen r) (rawDen t) (raw_represents r)
  have hT : Γ ⊢[PRAAx] represents t T D :=
    GaussianRationalSyntheticDivision.rescale_to t (rawGaussian t) (rawDen t) (rawDen r)
      D (raw_represents t) (mul_comm _ _)
  have hlow : Γ ⊢[PRAAx] le L ((B*B)*normSq R) :=
    lower_to_cleared r R D A B hD hB hR hr
  have hupper : Γ ⊢[PRAAx] le (V*normSq E) ((k*A)*(k*A)*(D*D)) :=
    bounded_to_cleared (qsub r t) E D (k*A) H hD hH (qsub_represents _ _ _ _ _ hD hR hT) herr
  have htri := weighted_square_triangle (Γ := Γ) R T k
  have hscaled : Γ ⊢[PRAAx] le (C*L) (C*(V*normSq T)) := by
    apply le_of_eq_add (d :=
      V*monus (C*normSq T+succ k*normSq E) (k*normSq R) +
      (k*succ k*succ k)*monus ((B*B)*normSq R) L +
      succ k*monus ((k*A)*(k*A)*(D*D)) (V*normSq E))
    dsimp only [C, V, H, L, E] at htri hlow hupper ⊢
    ipra_lc 𝔞((succ k*B)*(succ k*B))*natEq (eq_add_of_le htri) +
      𝔞(k*succ k*succ k)*natEq (eq_add_of_le hlow) + 𝔞(succ k)*natEq (eq_add_of_le hupper)
  exact lower_from_representation t T D A H hD hH hT (Common.mul_cancel_le hC hscaled)

end LeanProofs.IPRA.Analysis.GaussianRationalWeightedApartness
