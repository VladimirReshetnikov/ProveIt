import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# An augmentation-factorization criterion

This file proves an algebraic criterion only. It does not assert that any
geometrically defined family satisfies the kernel containment below.

For a linear map `v : U →ₗ[k] V` and a functional `aug : U →ₗ[k] k`, the
functional `aug` extends through `v` precisely when every relation killed by
`v` is also killed by `aug`.

The point-family corollary says that a functional taking the value `1` on
every point exists precisely when every finitely supported linear relation
among those points has coefficient sum zero. No finite-dimensionality or
finiteness of the index type is required.
-/

namespace AugmentationFactor

variable {k U V : Type*} [Field k]
  [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]

/-- A functional factors through a linear map if and only if it vanishes on
that map's kernel. This is an algebraic equivalence, not a geometric claim. -/
theorem exists_factor_iff_ker_le (v : U →ₗ[k] V) (aug : U →ₗ[k] k) :
    (∃ φ : V →ₗ[k] k, φ.comp v = aug) ↔ v.ker ≤ aug.ker := by
  change aug ∈ LinearMap.range v.dualMap ↔ v.ker ≤ aug.ker
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  simp only [Submodule.mem_dualAnnihilator, IsConcreteLE.le_iff, LinearMap.mem_ker]

variable {ι : Type*}

/-- The augmentation on finitely supported coefficient families: every
standard basis vector is sent to `1`. -/
noncomputable def augmentation : (ι →₀ k) →ₗ[k] k :=
  Finsupp.linearCombination k (fun _ : ι ↦ (1 : k))

@[simp]
theorem augmentation_apply (c : ι →₀ k) :
    augmentation c = c.sum (fun _ a ↦ a) := by
  simp [augmentation, Finsupp.linearCombination_apply]

/-- A linear functional takes value `1` on every point precisely when the
augmentation vanishes on all relations among the points. -/
theorem exists_functional_eq_one_iff_ker_le (points : ι → V) :
    (∃ φ : V →ₗ[k] k, ∀ i, φ (points i) = 1) ↔
      (Finsupp.linearCombination k points).ker ≤
        (augmentation (k := k) (ι := ι)).ker := by
  rw [← exists_factor_iff_ker_le]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    rw [← Finsupp.linearCombination_linear_comp]
    exact congrArg (Finsupp.linearCombination k) (funext hφ)
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun i ↦ ?_⟩
    have hi := LinearMap.congr_fun hφ (Finsupp.single i (1 : k))
    simpa [augmentation] using hi

/-- An explicit coefficient version of the same criterion. The conclusion
that a relation has coefficient sum zero must be proved for any intended
geometric application; it is not supplied by this theorem. -/
theorem exists_functional_eq_one_iff_relations (points : ι → V) :
    (∃ φ : V →ₗ[k] k, ∀ i, φ (points i) = 1) ↔
      ∀ c : ι →₀ k, Finsupp.linearCombination k points c = 0 →
        c.sum (fun _ a ↦ a) = 0 := by
  rw [exists_functional_eq_one_iff_ker_le]
  simp only [IsConcreteLE.le_iff, LinearMap.mem_ker, augmentation_apply]

end AugmentationFactor

#print axioms AugmentationFactor.exists_factor_iff_ker_le
#print axioms AugmentationFactor.augmentation_apply
#print axioms AugmentationFactor.exists_functional_eq_one_iff_ker_le
#print axioms AugmentationFactor.exists_functional_eq_one_iff_relations
