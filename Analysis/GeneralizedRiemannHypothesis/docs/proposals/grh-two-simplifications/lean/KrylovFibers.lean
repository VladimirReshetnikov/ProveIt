import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Coset.Basic

/-! Count the covectors with prescribed values on an independent family.
For the hook calculation take `v i = (A ^ (i : ℕ)) x` and target values
zero except at the final index. -/

namespace HookCharacter

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem card_covectors_on_independent_family {d : ℕ} {v : Fin d → V}
    (hv : LinearIndependent K v) (target : Fin d → K) :
    Nat.card {ℓ : Module.Dual K V // ∀ i, ℓ (v i) = target i} =
      Nat.card K ^ (Module.finrank K V - d) := by
  classical
  let evaluation : Module.Dual K V →ₗ[K] (Fin d → K) :=
    LinearMap.pi (fun i => Module.Dual.eval K V (v i))
  let span : Subspace K V := Submodule.span K (Set.range v)
  let basis := Module.Basis.span hv
  have surjective : Function.Surjective evaluation := by
    intro values
    refine ⟨Subspace.dualLift span (basis.constr K values), ?_⟩
    funext i
    change Subspace.dualLift span (basis.constr K values) (v i) = values i
    rw [Subspace.dualLift_of_mem (Submodule.subset_span <| Set.mem_range_self i)]
    simpa only [basis, Module.Basis.span_apply] using basis.constr_basis K values i
  have rank_sum := evaluation.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surjective] at rank_sum
  simp at rank_sum
  let fiber := evaluation.toAddMonoidHom ⁻¹' ({target} : Set (Fin d → K))
  have identify : {ℓ : Module.Dual K V // ∀ i, ℓ (v i) = target i} ≃ fiber :=
    Equiv.subtypeEquivRight (fun _ => ⟨fun h => funext h, fun h => congrFun h⟩)
  have translate : fiber ≃ evaluation.ker :=
    AddMonoidHom.fiberEquivKerOfSurjective (f := evaluation.toAddMonoidHom) surjective target
  rw [Nat.card_congr (identify.trans translate), Module.natCard_eq_pow_finrank (K := K)]
  congr 1
  omega

end HookCharacter
