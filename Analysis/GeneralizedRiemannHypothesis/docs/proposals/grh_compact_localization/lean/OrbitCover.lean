import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! Constant multiplicity of a finite equivariant family on a transitive orbit.
In the application K/J indexes copies of the cell J·W₀. J need not be normal in K. -/
namespace CompactLocalization

variable {G X ι : Type*} [Group G] [MulAction G X] [MulAction G ι]
    [MulAction.IsPretransitive G X] [Finite ι]

/-- The number of cells containing x is constant and positive. This permits an
overlapping cover, avoiding a normality hypothesis on J in the group K. -/
theorem constant_cover_multiplicity (cells : ι → Set X)
    (transport : ∀ (g : G) (i : ι) (x : X), g • x ∈ cells (g • i) ↔ x ∈ cells i)
    {i₀ : ι} {x₀ : X} (h₀ : x₀ ∈ cells i₀) :
    ∃ c : ℕ, 0 < c ∧ ∀ x : X, Nat.card {i : ι // x ∈ cells i} = c := by
  let c := Nat.card {i : ι // x₀ ∈ cells i}
  have : Nonempty {i : ι // x₀ ∈ cells i} := ⟨⟨i₀, h₀⟩⟩
  refine ⟨c, Nat.card_pos, fun x ↦ ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
  let e : {i : ι // x₀ ∈ cells i} ≃ {i : ι // g • x₀ ∈ cells i} :=
    Equiv.subtypeEquiv (MulAction.toPerm g) (fun i ↦ (transport g i x₀).symm)
  exact Nat.card_congr e.symm

#print axioms constant_cover_multiplicity
end CompactLocalization
