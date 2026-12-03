import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-!
# Perturbation of an actual Gaussian-rational quotient

The term uses the existing normalized conjugate/norm reciprocal.
Two reciprocal bounds and one numerator radius pay for a difference
of quotients at the same denominator as the input errors.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalQuotientPerturbation

open_ipra
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower inverse_bound)
open GaussianNameReciprocal (inverse_distance_two)
open GaussianNameArithmetic (product_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotient (u x : PTm n) : PTm n := qmul u (reciprocal x)

ipra_subst quotient

/-- For denominator separations (1/B) and (1/D), the respective
numerator and denominator errors contribute (E B/K) and (M B D F/K). -/
theorem quotient_distance (u v x y E F B D M K : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hK : Γ ⊢[PRAAx] le one K)
    (hx : Γ ⊢[PRAAx] lower x one B) (hy : Γ ⊢[PRAAx] lower y one D)
    (hM : Γ ⊢[PRAAx] bounded v M one)
    (huv : Γ ⊢[PRAAx] distanceBounded u v E K) (hxy : Γ ⊢[PRAAx] distanceBounded x y F K) :
    Γ ⊢[PRAAx] distanceBounded (quotient u x) (quotient v y) (E*B+M*(B*D*F)) K :=
  product_distance u v (reciprocal x) (reciprocal y) E (B*D*F) K B M hK huv
    (inverse_distance_two x y B D F K hB hD hK hx hy hxy)
    (inverse_bound x one B (le_refl one) hB hx) hM

end LeanProofs.IPRA.Analysis.GaussianRationalQuotientPerturbation
