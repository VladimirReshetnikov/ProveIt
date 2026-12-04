import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ProgressionEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.ModulusEndpoint

/-!
# iPRA transfer of raw bounds through a common first layer

Use two independent one-cutoff envelopes for each product. The budget
includes twice the lower-cutoff exponent and once the upper-cutoff
exponent in each direction.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralRatioAlgebra

open_ipra
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (primeProduct)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The literal root-degree product is bounded below by its first layer
and above by that layer with the square-root-supported remainder. -/
theorem packet_product_envelope (m y : PTm k)
    (hm : Γ ⊢[PRAAx] le one m) (hy : Γ ⊢[PRAAx] le two y) :
    let A := app primeProduct (five m zero zero (succ zero) y)
    let F := firstLayer' m y
    let R := succ (blog y)*m*blog y*succ (isqrt y)
    Γ ⊢[PRAAx] le F A ⋏ le A (F*pw two R) := by
  let A := app primeProduct (five m zero zero (succ zero) y)
  let F := firstLayer' m y
  let R := succ (blog y)*m*blog y*succ (isqrt y)
  have e : Γ ⊢[PRAAx] A ≐ F*higherLayers m y := prime_product_split m y hm hy
  have top := le_trans (higher_layers_le m y hm hy) (nested_pw_le_dyadic (le_trans le_one_two hy) m (succ (isqrt y)))
  exact .andI (le_of_eq_mul_one_le e (higher_layers_pos m y))
    (le_congr e.eqSymm (.eqRefl _) (mul_le_mul_left _ top))

/-- If both products share a lower factor and the same dyadic envelope,
each is at most the other times the envelope factor. -/
theorem compare_envelopes {A C F R : PTm k}
    (ha : Γ ⊢[PRAAx] le F A ⋏ le A (F*pw two R))
    (hc : Γ ⊢[PRAAx] le F C ⋏ le C (F*pw two R)) :
    Γ ⊢[PRAAx] le A (C*pw two R) ⋏ le C (A*pw two R) :=
  .andI (le_trans ha.andE₂ (mul_le_mul_right _ hc.andE₁))
    (le_trans hc.andE₂ (mul_le_mul_right _ ha.andE₁))

/-- Both signed raw ratios transfer inside iPRA. The lower product is
squared, so its dyadic comparison exponent contributes twice. -/
theorem transfer_raw_ratios {A₁ A₂ C₁ C₂ L H R : PTm k}
    (low : Γ ⊢[PRAAx] le A₁ (C₁*pw two L) ⋏ le C₁ (A₁*pw two L))
    (high : Γ ⊢[PRAAx] le A₂ (C₂*pw two H) ⋏ le C₂ (A₂*pw two H))
    (forward : Γ ⊢[PRAAx] le (two*C₂) ((C₁*C₁)*pw two R))
    (backward : Γ ⊢[PRAAx] le (C₁*C₁) (C₂*pw two R)) :
    let E := R+(L+L)+H
    Γ ⊢[PRAAx] le (two*A₂) ((A₁*A₁)*pw two E) ⋏ le (A₁*A₁) (A₂*pw two E) := by
  let E := R+(L+L)+H
  let l := pw two L
  let h := pw two H
  let r := pw two R
  have exp : Γ ⊢[PRAAx] pw two E ≐ r*(l*l)*h :=
    (pw_add _ _ _).eqTrans (congrMul
      ((pw_add _ _ _).eqTrans (congrMul (.eqRefl _) (pw_add _ _ _))) (.eqRefl _))
  have f₁ : Γ ⊢[PRAAx] le (two*A₂) ((two*C₂)*h) :=
    le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm (mul_le_mul_left _ high.andE₁)
  have f₂ := mul_le_mul_right h forward
  have f₃ := mul_le_mul_right h (mul_le_mul_right r (Common.mul_le_mul low.andE₂ low.andE₂))
  have ef : Γ ⊢[PRAAx] ((A₁*l)*(A₁*l))*r*h ≐ (A₁*A₁)*pw two E :=
    (show Γ ⊢[PRAAx] ((A₁*l)*(A₁*l))*r*h ≐ (A₁*A₁)*(r*(l*l)*h) from by ipra_ring)
      |>.eqTrans (congrMul (.eqRefl _) exp.eqSymm)
  have b₁ : Γ ⊢[PRAAx] le (A₁*A₁) ((C₁*C₁)*(l*l)) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul low.andE₁ low.andE₁)
  have b₂ := mul_le_mul_right (l*l) backward
  have b₃ := mul_le_mul_right (l*l) (mul_le_mul_right r high.andE₂)
  have eb : Γ ⊢[PRAAx] ((A₂*h)*r)*(l*l) ≐ A₂*pw two E :=
    (show Γ ⊢[PRAAx] ((A₂*h)*r)*(l*l) ≐ A₂*(r*(l*l)*h) from by ipra_ring)
      |>.eqTrans (congrMul (.eqRefl _) exp.eqSymm)
  exact .andI (le_congr (.eqRefl _) ef (le_trans f₁ (le_trans f₂ f₃)))
    (le_congr (.eqRefl _) eb (le_trans b₁ (le_trans b₂ b₃)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralRatioAlgebra
