import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Algebra.Basic

namespace RootFixed

/-- A power of a twisted permutation detects the stabilizer of its linear part. -/
theorem fixed_iff {X : Type*} (a σ γ : X → X) (m : ℕ)
    (hi : Function.Injective a) (hp : (a ∘ σ)^[m] = γ)
    (hstab : ∀ x, γ x = x → a x = x) (x : X) :
    (a ∘ σ) x = x ↔ γ x = x ∧ σ x = x := by
  constructor
  · intro h
    have hg : γ x = x := hp ▸ Function.iterate_fixed h m
    exact ⟨hg, hi (h.trans (hstab x hg).symm)⟩
  · rintro ⟨hg, hs⟩
    simpa only [Function.comp_apply, hs] using hstab x hg

/-- The GL root chosen in the source has the following universal property. -/
def InGeneratedAlgebra {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (g a : A) : Prop := ∀ S : Subalgebra K A, g ∈ S → a ∈ S

theorem generated_iff {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (g a : A) :
    InGeneratedAlgebra (K := K) g a ↔ a ∈ Algebra.adjoin K ({g} : Set A) := by
  constructor
  · intro h
    exact h _ (Algebra.subset_adjoin (Set.mem_singleton g))
  · intro ha S hg
    exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hg)) ha

/-- Commutation with a marked set passes from the norm to its chosen linear part. -/
theorem centralizer {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    {g a : A} (h : InGeneratedAlgebra (K := K) g a) (Z : Set A)
    (hg : g ∈ Subalgebra.centralizer K Z) : a ∈ Subalgebra.centralizer K Z :=
  h _ hg

section Flags
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- An intrinsic stabilizer algebra, for use with any stage of a flag. -/
def preserving (U : Submodule K M) : Subalgebra K (Module.End K M) where
  carrier := {f | ∀ u ∈ U, f u ∈ U}
  mul_mem' hf hg u hu := hf _ (hg u hu)
  add_mem' hf hg u hu := U.add_mem (hf u hu) (hg u hu)
  algebraMap_mem' c _u hu := U.smul_mem c hu

theorem preserves_of_generated {g a : Module.End K M}
    (h : InGeneratedAlgebra (K := K) g a) (U : Submodule K M)
    (hg : ∀ x ∈ U, g x ∈ U) : ∀ x ∈ U, a x ∈ U :=
  h (preserving U) hg

end Flags
end RootFixed
#print axioms RootFixed.fixed_iff
#print axioms RootFixed.generated_iff
#print axioms RootFixed.centralizer
#print axioms RootFixed.preserves_of_generated
