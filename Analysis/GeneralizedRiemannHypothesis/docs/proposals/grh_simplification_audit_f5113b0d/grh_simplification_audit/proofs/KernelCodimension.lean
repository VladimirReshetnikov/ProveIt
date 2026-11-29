import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-! # The dimension estimate for the forbidden-hyperplane projector

This file concerns only finite-dimensional linear algebra. It does not assume
that the maps commute, and does not use finite-group character theory.
The finite-group adapter supplies the rank of each subgroup average.
-/

namespace HyperplaneKernel

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]
  {I : Type*} [Fintype I]

/-- The codimension of an intersection of kernels is at most the sum of
the ranks. The maps may have different target spaces. -/
theorem finrank_le_iInf_ker_add_sum_range
    {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (f : ∀ i, V →ₗ[K] W i) :
    finrank K V ≤ finrank K (⨅ i, LinearMap.ker (f i) : Submodule K V) +
      ∑ i, finrank K (LinearMap.range (f i)) := by
  let F : V →ₗ[K] (∀ i, LinearMap.range (f i)) :=
    LinearMap.pi fun i ↦ (f i).rangeRestrict
  have hker : LinearMap.ker F = ⨅ i, LinearMap.ker (f i) := by
    simp only [F, LinearMap.ker_pi, LinearMap.ker_rangeRestrict]
  have hrange : finrank K (LinearMap.range F) ≤
      ∑ i, finrank K (LinearMap.range (f i)) := by
    simpa only [Module.finrank_pi_fintype] using
      (LinearMap.range F).finrank_le
  have hnull := F.finrank_range_add_finrank_ker
  rw [hker] at hnull
  rw [← hnull, Nat.add_comm]
  exact Nat.add_le_add_left hrange _

/-- Uniform-rank version, in the form used for conjugate subgroup averages. -/
theorem finrank_le_iInf_ker_add_card_mul
    (f : I → V →ₗ[K] V) (b : ℕ)
    (h : ∀ i, finrank K (LinearMap.range (f i)) ≤ b) :
    finrank K V ≤ finrank K (⨅ i, LinearMap.ker (f i) : Submodule K V) +
      Fintype.card I * b := by
  calc
    finrank K V ≤ finrank K (⨅ i, LinearMap.ker (f i) : Submodule K V) +
        ∑ i, finrank K (LinearMap.range (f i)) :=
      finrank_le_iInf_ker_add_sum_range f
    _ ≤ finrank K (⨅ i, LinearMap.ker (f i) : Submodule K V) +
        Fintype.card I * b := by
      apply Nat.add_le_add_left
      simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ h i)

/-- The same bound after a projector onto the intersection is constructed. -/
theorem finrank_le_range_add_card_mul
    (f : I → V →ₗ[K] V) (Q : V →ₗ[K] V) (b : ℕ)
    (hQ : LinearMap.range Q = ⨅ i, LinearMap.ker (f i))
    (h : ∀ i, finrank K (LinearMap.range (f i)) ≤ b) :
    finrank K V ≤ finrank K (LinearMap.range Q) + Fintype.card I * b := by
  rw [hQ]
  exact finrank_le_iInf_ker_add_card_mul f b h

end HyperplaneKernel
