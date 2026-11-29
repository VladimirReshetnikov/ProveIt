import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Reduction to self-adjoint elements of a commutant

This file checks the algebraic `H + i K` step only. It does not prove the
determinant/logarithm identity on reducing subspaces, a spectral theorem, or
the GRH repository's complete weighted-trace identity.

A complex linear map that vanishes on the self-adjoint elements of a
star-closed complex subspace vanishes on the entire subspace. In particular,
the commutant of an element and its adjoint is such a subspace. The final
theorem states this consequence for finite complex matrices.
-/

namespace SelfAdjointReduction

section StarModule

variable {W Z : Type*} [AddCommGroup W] [Module ℂ W]
  [StarAddMonoid W] [StarModule ℂ W]
  [AddCommGroup Z] [Module ℂ Z]

/-- Vanishing on self-adjoint elements suffices on a star-closed complex
subspace. The codomain can be any complex vector space. -/
theorem linearMap_eq_zero_of_selfAdjoint
    (S : Submodule ℂ W) (hstar : ∀ x ∈ S, star x ∈ S)
    (F : W →ₗ[ℂ] Z)
    (hF : ∀ x ∈ S, IsSelfAdjoint x → F x = 0)
    {x : W} (hx : x ∈ S) : F x = 0 := by
  have hRe : (realPart x : W) ∈ S := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact S.smul_mem _ (S.add_mem hx (hstar x hx))
  have hIm : (imaginaryPart x : W) ∈ S := by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact S.smul_mem _ (S.smul_mem _ (S.sub_mem hx (hstar x hx)))
  calc
    F x = F ((realPart x : W) + Complex.I • (imaginaryPart x : W)) :=
      congrArg F (realPart_add_I_smul_imaginaryPart x).symm
    _ = 0 := by
      rw [map_add, map_smul,
        hF _ hRe (realPart x).property,
        hF _ hIm (imaginaryPart x).property]
      simp

end StarModule

section StarAlgebra

variable {R Z : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
  [AddCommGroup Z] [Module ℂ Z]

/-- A complex linear map on a star algebra vanishes on the common commutant
of `T` and `star T` as soon as it vanishes on its self-adjoint elements. -/
theorem linearMap_eq_zero_on_commutant
    (F : R →ₗ[ℂ] Z) (T : R)
    (hF : ∀ B : R, IsSelfAdjoint B →
      Commute B T → Commute B (star T) → F B = 0)
    {A : R} (hAT : Commute A T) (hATstar : Commute A (star T)) : F A = 0 := by
  let S : Submodule ℂ R :=
    { carrier := {B | Commute B T ∧ Commute B (star T)}
      zero_mem' := ⟨Commute.zero_left _, Commute.zero_left _⟩
      add_mem' := fun hB hC ↦ ⟨hB.1.add_left hC.1, hB.2.add_left hC.2⟩
      smul_mem' := fun z B hB ↦ ⟨hB.1.smul_left z, hB.2.smul_left z⟩ }
  have hstar : ∀ B ∈ S, star B ∈ S := by
    intro B hB
    exact ⟨hB.2.star_left, hB.1.star_star⟩
  exact linearMap_eq_zero_of_selfAdjoint S hstar F
    (fun B hB hself ↦ hF B hself hB.1 hB.2) ⟨hAT, hATstar⟩

end StarAlgebra

section Matrices

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix version: a complex linear functional vanishing on all Hermitian
matrices commuting with `T` and `Tᴴ` vanishes on every matrix in that common
commutant. Neither `A` nor `T` is assumed normal. -/
theorem matrix_functional_eq_zero_of_hermitian
    (F : Matrix n n ℂ →ₗ[ℂ] ℂ) (T : Matrix n n ℂ)
    (hF : ∀ B : Matrix n n ℂ, Bᴴ = B →
      Commute B T → Commute B Tᴴ → F B = 0)
    {A : Matrix n n ℂ} (hAT : Commute A T) (hATstar : Commute A Tᴴ) : F A = 0 := by
  exact linearMap_eq_zero_on_commutant F T
    (fun B hB hBT hBTstar ↦ hF B hB hBT hBTstar) hAT hATstar

end Matrices

end SelfAdjointReduction

#print axioms SelfAdjointReduction.linearMap_eq_zero_of_selfAdjoint
#print axioms SelfAdjointReduction.linearMap_eq_zero_on_commutant
#print axioms SelfAdjointReduction.matrix_functional_eq_zero_of_hermitian
