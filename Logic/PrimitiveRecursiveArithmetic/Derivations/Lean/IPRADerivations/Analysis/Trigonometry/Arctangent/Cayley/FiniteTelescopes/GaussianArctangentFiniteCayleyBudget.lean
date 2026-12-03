import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure
import IPRADerivations.Foundations.FiniteHausdorff

/-!
# Dyadic error budget for the arctangent Cayley telescope

For any mesh size dominating the requested dyadic precision, the
exponential stage absorbs the number of mesh increments. The resulting
bound is uniform in the mesh.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianArctangentCayleyBudget

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.FiniteHausdorff (sum_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def stage (p M : PTm n) : PTm n := p+two*M

ipra_subst stage

theorem stage_ge (p M : PTm n) : Γ ⊢[PRAAx] le p (stage p M) :=
  le_add_right _ _

theorem stage_absorbs_mesh (p M : PTm n) : Γ ⊢[PRAAx] le (M*unit p) (unit (stage p M)) := by
  have hstep : Γ ⊢[PRAAx] le M (two*M) := by ipra_le 𝔞 M
  have hg := le_trans (le_trans (le_succ_self M) (RationalClosure.succ_le_two_pow M))
    (pw_le_pw_exp (le_succ_self one) hstep)
  exact le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_add two p (two*M)).eqSymm)
    (le_mul_mono hg (le_refl (unit p)))

theorem budget (A p M : PTm n) (hm : Γ ⊢[PRAAx] le (unit p) M) :
    Γ ⊢[PRAAx] le (M*(A*unit (stage p M)+(M*M))*unit p)
      ((A+one)*((M*M)*unit (stage p M))) := by
  let U := unit (stage p M)
  have first := le_mul_mono (le_refl (M*(A*U))) hm
  have second := le_mul_mono (le_refl (M*M)) (stage_absorbs_mesh (Γ := Γ) p M)
  exact le_congr (by ipra_ring) (by ipra_ring) (sum_mono first second)


end LeanProofs.IPRA.Analysis.GaussianArctangentCayleyBudget
