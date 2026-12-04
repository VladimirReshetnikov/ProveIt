import IPRADerivations.Analysis.Trigonometry.Arctangent.Cayley.FiniteTelescopes.GaussianArctangentFiniteCayleyBudget
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfPiName
import IPRADerivations.AnalyticNumberTheory.Zeta.ZetaFiniteContract

/-!
# Dyadic error budget for the arctangent Cayley telescope

The original quadrature mesh dominates the requested dyadic precision.
The exponential stage absorbs the number of mesh increments, so a sum
of local errors bounded by `A/M² + 2^(-s)` has norm at most
`(A+1)/2^p` at the original mesh.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianArctangentCayleyBudget

open_ipra
open GaussianGammaHalfPiName (meshAt meshIndex orderAt unit_mono)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open WallisFinite (Dm)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.FiniteHausdorff (sum_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem dm_positive (m : PTm n) : Γ ⊢[PRAAx] le one (Dm m) := by
  have hs : Γ ⊢[PRAAx] le one (succ m) := zero_lt_succ m
  exact positive_product (num 16*unit m) (succ m*succ m)
    (positive_product (num 16) (unit m) (by ipra_le 15) (unit_positive m))
    (positive_product _ _ hs hs)

private theorem unit_le_mesh_index (p : PTm n) : Γ ⊢[PRAAx] le (unit p) (meshIndex p) :=
  le_congr (one_mul _) (.eqRefl _)
    (le_mul_mono (positive_product (num 8) (Dm (orderAt p)) (by ipra_le 7)
      (dm_positive (orderAt p))) (le_refl _))

theorem mesh_two (p : PTm n) : Γ ⊢[PRAAx] le two (meshAt p) := by
  have h := le_trans (unit_positive (Γ := Γ) p) (unit_le_mesh_index p)
  unfold meshAt
  ipra_le sl h

theorem mesh_ge_unit (p : PTm n) : Γ ⊢[PRAAx] le (unit p) (meshAt p) :=
  le_trans (unit_le_mesh_index p) (le_succ_self _)

theorem mesh_budget (p : PTm n) : Γ ⊢[PRAAx]
    le (meshAt p*(num 128*unit (stage p (meshAt p))+(meshAt p*meshAt p))*unit p)
      (num 129*((meshAt p*meshAt p)*unit (stage p (meshAt p)))) :=
  le_congr (.eqRefl _) (by ipra_ring) (budget (num 128) p (meshAt p) (mesh_ge_unit p))

theorem actual_original_arctangent_exponential_mesh_budget_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (le (meshAt (var 0)*(num 128*unit (stage (var 0) (meshAt (var 0)))+
        (meshAt (var 0)*meshAt (var 0)))*unit (var 0))
        (num 129*((meshAt (var 0)*meshAt (var 0))*unit (stage (var 0) (meshAt (var 0)))))) :=
  closeUniv 1 (mesh_budget _)

end LeanProofs.IPRA.Analysis.GaussianArctangentCayleyBudget
