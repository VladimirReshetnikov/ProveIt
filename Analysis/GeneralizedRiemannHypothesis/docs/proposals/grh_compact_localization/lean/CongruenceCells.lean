import Mathlib.Topology.Compactness.Compact

/-! Compact support separation for the explicit congruence-cell variant. -/

open Set
namespace CompactLocalization

/-- A compact support which misses the exact fibre misses a cell of any prescribed minimum depth. -/
theorem exists_deep_disjoint {X : Type*} [TopologicalSpace X] {D : Set X}
    (B : ℕ → Set X) (hD : IsCompact D) (hB : ∀ m, IsClosed (B m))
    (hnested : Antitone B) (hsep : Disjoint D (⋂ m, B m)) (R : ℕ) :
    ∃ m, R < m ∧ Disjoint D (B m) := by
  obtain ⟨m, hm⟩ := hD.elim_directed_family_closed B hB hsep
    (fun a b ↦ ⟨max a b, hnested (le_max_left _ _), hnested (le_max_right _ _)⟩)
  exact ⟨max m (R + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self R) (le_max_right _ _),
    hm.mono_right (hnested (le_max_left _ _))⟩

#print axioms exists_deep_disjoint
end CompactLocalization
