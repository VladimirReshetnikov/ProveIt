import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count ordered tuples according to their actual span in a finite module. -/
namespace TuplePacking
variable {R A : Type*} [Ring R] [AddCommGroup A] [Module R A] (s : ℕ)

abbrev Generators (M : Submodule R A) :=
  {x : Fin s → M // Submodule.span R (Set.range x) = ⊤}

private theorem map_span_tuple (M : Submodule R A) (x : Fin s → M) :
    (Submodule.span R (Set.range x)).map M.subtype =
      Submodule.span R (Set.range (fun i => (x i : A))) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

/-- Each tuple occurs exactly once, as a generating tuple of its own span. -/
noncomputable def tupleEquiv :
    (Σ M : Submodule R A, Generators s M) ≃ (Fin s → A) :=
  Equiv.ofBijective (fun z i => (z.2.1 i : A)) <| by
    constructor
    · rintro ⟨M, x⟩ ⟨N, y⟩ h
      have proj (D : Submodule R A) (z : Generators s D) :
          Submodule.span R (Set.range (fun i => (z.1 i : A))) = D := by
        rw [← map_span_tuple, z.2, Submodule.map_top, Submodule.range_subtype]
      have hMN : M = N := (proj M x).symm.trans ((congrArg
        (fun f : Fin s → A => Submodule.span R (Set.range f)) h).trans (proj N y))
      subst N
      congr 1
      apply Subtype.ext
      funext i
      exact Subtype.ext (congrFun h i)
    · intro a
      let M := Submodule.span R (Set.range a)
      let x : Fin s → M := fun i => ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩
      have hx : Submodule.span R (Set.range x) = ⊤ := by
        apply Submodule.map_injective_of_injective M.injective_subtype
        rw [map_span_tuple, Submodule.map_top, Submodule.range_subtype]
      exact ⟨⟨M, x, hx⟩, rfl⟩

noncomputable local instance submoduleFintype [Finite A] : Fintype (Submodule R A) := by
  let _ : Finite (Submodule R A) := Finite.of_injective
    (fun M : Submodule R A => (M : Set A)) SetLike.coe_injective
  exact Fintype.ofFinite _

theorem sum_generators [Finite A] :
    ∑ M : Submodule R A, Nat.card (Generators s M) = Nat.card A ^ s := by
  classical
  calc
    _ = Nat.card (Σ M : Submodule R A, Generators s M) := Nat.card_sigma.symm
    _ = Nat.card (Fin s → A) := Nat.card_congr (tupleEquiv s)
    _ = _ := by rw [Nat.card_fun, Nat.card_fin]

#print axioms TuplePacking.sum_generators
end TuplePacking
