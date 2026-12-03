import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Descending finite integral jet coefficient equations

The coefficients of the auxiliary polynomial in the curve parameters
enter the normalized source substitution linearly. For coefficients
already in a marked valuation ring, an integral solution over a larger
local domain descends to the same marked ring.
-/

namespace New

open TensorProduct

open scoped BigOperators TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

private theorem mem_span_of_faithfullyFlat_tensor [Module.FaithfullyFlat A B]
    {I M : Type*} [AddCommGroup M] [Module A M] (u : I → M) (v : M)
    (h : (1 : B) ⊗ₜ[A] v ∈ Submodule.span B (Set.range fun i => (1 : B) ⊗ₜ[A] u i)) :
    v ∈ Submodule.span A (Set.range u) := by
  let P := Submodule.span A (Set.range u)
  let q := AlgebraTensorModule.lTensor B B P.mkQ
  have hz :
      Submodule.span B (Set.range fun i => (1 : B) ⊗ₜ[A] u i) ≤ LinearMap.ker q := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    have hi : u i ∈ P := Submodule.subset_span ⟨i, rfl⟩
    rw [← P.ker_mkQ, LinearMap.mem_ker] at hi
    change q ((1 : B) ⊗ₜ[A] u i) = 0
    simp only [q, AlgebraTensorModule.lTensor_tmul, hi, tmul_zero]
  have eq : (1 : B) ⊗ₜ[A] P.mkQ v = 0 := by
    simpa only [LinearMap.mem_ker, q, AlgebraTensorModule.lTensor_tmul] using hz h
  have eq' : P.mkQ v = 0 :=
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) (M ⧸ P))
      (by simpa only [TensorProduct.mk_apply, tmul_zero] using eq)
  change v ∈ P
  rw [← P.ker_mkQ]
  exact eq'

/-- A finite matrix equation with coefficients in the base ring has
a base solution if it has a solution over a faithfully flat algebra. -/
theorem exists_finite_linear_solution_of_faithfullyFlat [Module.FaithfullyFlat A B]
    {I J : Type*} [Fintype I] [Fintype J] (C : I → J → A) (v : J → A)
    (w : I → B) (h : ∀ j, ∑ i, w i * algebraMap A B (C i j) = algebraMap A B (v j)) :
    ∃ u : I → A, ∀ j, ∑ i, u i * C i j = v j := by
  classical
  let e := TensorProduct.piScalarRight A B B J
  have eq : ∑ i, w i • ((1 : B) ⊗ₜ[A] C i) = (1 : B) ⊗ₜ[A] v := by
    apply e.injective
    funext j
    have hmul (a : A) (b : B) : a • b = algebraMap A B a * b := Algebra.smul_def a b
    simpa only [e, map_sum, map_smul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, Pi.smul_apply, Finset.sum_apply, hmul,
      mul_one, smul_eq_mul] using h j
  have mem : (1 : B) ⊗ₜ[A] v ∈ Submodule.span B (Set.range fun i => (1 : B) ⊗ₜ[A] C i) :=
    (Submodule.mem_span_range_iff_exists_fun B).mpr ⟨w, eq⟩
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
    (mem_span_of_faithfullyFlat_tensor C v mem)
  exact ⟨u, fun j => by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hu j⟩

/-- In particular a local injection from a valuation domain into a
local domain needs no field extension for these finite equations. -/
theorem exists_finite_linear_solution_of_valuation_domain
    [IsDomain A] [ValuationRing A] [IsDomain B] [IsLocalRing B] [FaithfulSMul A B]
    [IsLocalHom (algebraMap A B)] {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → A) (v : J → A) (w : I → B)
    (h : ∀ j, ∑ i, w i * algebraMap A B (C i j) = algebraMap A B (v j)) :
    ∃ u : I → A, ∀ j, ∑ i, u i * C i j = v j := by
  have : Module.IsTorsionFree A B := inferInstance
  have : Module.Flat A B := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact exists_finite_linear_solution_of_faithfullyFlat C v w h

end New
