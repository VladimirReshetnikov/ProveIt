import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Kernel size after reduction

For a finite module, an endomorphism has equally large kernel and cokernel.
After a surjective change of module, the reduced cokernel is a quotient of
the original cokernel. Their combination bounds the kernel of a reduced
square matrix by its original cokernel index.
-/

namespace FiniteCokernel

open LinearMap Submodule

variable {R M V : Type*} [Ring R] [AddCommGroup M] [AddCommGroup V]
  [Module R M] [Module R V]

/-- Every endomorphism of a finite module has equicardinal kernel and cokernel. -/
theorem card_ker_eq_card_coker [Finite V] (g : V →ₗ[R] V) :
    Nat.card (ker g) = Nat.card (V ⧸ range g) :=
  (AddSubgroup.index_range (f := g.toAddMonoidHom)).symm

/-- A surjection of modules intertwining endomorphisms induces a surjection
of their cokernels. This part also holds for infinite modules. -/
theorem exists_surjective_coker_map (f : M →ₗ[R] M) (g : V →ₗ[R] V)
    (π : M →ₗ[R] V) (hπ : Function.Surjective π)
    (hcomm : ∀ x, π (f x) = g (π x)) :
    ∃ q : (M ⧸ range f) →ₗ[R] (V ⧸ range g), Function.Surjective q := by
  have hmap : range f ≤ (range g).comap π := by
    rintro _ ⟨x, rfl⟩
    exact ⟨π x, (hcomm x).symm⟩
  refine ⟨(range f).mapQ (range g) π hmap, ?_⟩
  intro y
  obtain ⟨v, rfl⟩ := (range g).mkQ_surjective y
  obtain ⟨x, rfl⟩ := hπ v
  exact ⟨(range f).mkQ x, rfl⟩

/-- The finite reduced kernel is bounded by the index upstairs. -/
theorem card_reduced_ker_le [Finite V] (f : M →ₗ[R] M) [Finite (M ⧸ range f)]
    (g : V →ₗ[R] V) (π : M →ₗ[R] V) (hπ : Function.Surjective π)
    (hcomm : ∀ x, π (f x) = g (π x)) :
    Nat.card (ker g) ≤ Nat.card (M ⧸ range f) := by
  obtain ⟨q, hq⟩ := exists_surjective_coker_map f g π hπ hcomm
  rw [card_ker_eq_card_coker g]
  exact Nat.card_le_card_of_surjective q hq

/-- After splitting off the free coordinates, count any family of
pairwise distinct rows annihilating the given sublattice. -/
theorem card_distinct_rows_le {A T : Type*} [Finite V] [Finite T]
    (f : M →ₗ[R] M) [Finite (M ⧸ range f)] (g : V →ₗ[R] V)
    (π : M →ₗ[R] V) (hπ : Function.Surjective π)
    (hcomm : ∀ x, π (f x) = g (π x))
    (rows : A → V × T) (distinct : Function.Injective rows)
    (annihilate : ∀ a, g (rows a).1 = 0) :
    Nat.card A ≤ Nat.card (M ⧸ range f) * Nat.card T := by
  let pack (a : A) : ker g × T := (⟨(rows a).1, annihilate a⟩, (rows a).2)
  have hinj : Function.Injective pack := by
    intro a b hab
    apply distinct
    exact Prod.ext (congrArg (fun z : ker g × T ↦ z.1.val) hab)
      (congrArg (fun z : ker g × T ↦ z.2) hab)
  calc
    Nat.card A ≤ Nat.card (ker g × T) := Nat.card_le_card_of_injective pack hinj
    _ = Nat.card (ker g) * Nat.card T := Nat.card_prod _ _
    _ ≤ Nat.card (M ⧸ range f) * Nat.card T :=
      Nat.mul_le_mul_right _ (card_reduced_ker_le f g π hπ hcomm)

/-- Version for an actual reduction modulo a stable submodule. The distinguished
coordinates are integral representatives; only their residue classes must
be distinct when combined with the free coordinates. -/
theorem card_rows_mod_submodule_le {A T : Type*} [Finite T]
    (f : M →ₗ[R] M) [Finite (M ⧸ range f)] (I : Submodule R M)
    [Finite (M ⧸ I)] (stable : I ≤ I.comap f) (row : A → M) (free : A → T)
    (distinct : Function.Injective fun a ↦ (I.mkQ (row a), free a))
    (annihilate : ∀ a, f (row a) ∈ I) :
    Nat.card A ≤ Nat.card (M ⧸ range f) * Nat.card T := by
  apply card_distinct_rows_le f (I.mapQ I f stable) I.mkQ I.mkQ_surjective
    (fun _ ↦ rfl) _ distinct
  intro a
  change I.mkQ (f (row a)) = 0
  exact (Submodule.Quotient.mk_eq_zero I).2 (annihilate a)

/-- The kernel of a surjection accounts for the ratio of the two ambient sizes. -/
theorem card_ker_mul_card_target (q : M →ₗ[R] V) (hq : Function.Surjective q) :
    Nat.card (ker q) * Nat.card V = Nat.card M :=
  AddSubgroup.card_ker_mul_card_of_surjective (f := q.toAddMonoidHom) hq

/-- Pull a finite kernel back through an arbitrary surjection. This counts
annihilating rows without choosing a complementary basis. -/
theorem card_ker_comp_of_surjective [Finite V] (q : M →ₗ[R] V)
    (hq : Function.Surjective q) (g : V →ₗ[R] V) :
    Nat.card (ker (g.comp q)) = Nat.card (ker q) * Nat.card (ker g) := by
  have hrange : range (g.comp q) = range g :=
    range_comp_of_range_eq_top g (range_eq_top.mpr hq)
  have hg : Nat.card (ker g) * Nat.card (range g) = Nat.card V :=
    AddSubgroup.card_ker_mul_card_range g.toAddMonoidHom
  have hcomp : Nat.card (ker (g.comp q)) * Nat.card (range (g.comp q)) = Nat.card M :=
    AddSubgroup.card_ker_mul_card_range (g.comp q).toAddMonoidHom
  rw [hrange] at hcomp
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := range g))
  rw [hcomp, mul_assoc, hg, card_ker_mul_card_target q hq]

end FiniteCokernel

#print axioms FiniteCokernel.card_ker_eq_card_coker
#print axioms FiniteCokernel.exists_surjective_coker_map
#print axioms FiniteCokernel.card_reduced_ker_le
#print axioms FiniteCokernel.card_distinct_rows_le
#print axioms FiniteCokernel.card_rows_mod_submodule_le
#print axioms FiniteCokernel.card_ker_mul_card_target
#print axioms FiniteCokernel.card_ker_comp_of_surjective
