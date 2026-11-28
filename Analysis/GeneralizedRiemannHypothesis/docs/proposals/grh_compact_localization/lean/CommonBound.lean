import Mathlib.Topology.Compactness.Compact

/-! A common radius for the finitely many continuous projector increments on the
compact part of the primary fibre meeting the test support. -/

namespace CompactLocalization

open Set

theorem common_witness_bound {X V J : Type*} [TopologicalSpace X] [TopologicalSpace V]
    [Finite J] {S : Set X} (hS : IsCompact S) (d : J → X → V)
    (hd : ∀ j, ContinuousOn (d j) S)
    (ball : ℕ → Set V) (ho : ∀ n, IsOpen (ball n)) (hm : Monotone ball)
    (hex : ∀ v : V, ∃ n, v ∈ ball n) :
    ∃ n, ∀ j, ∀ x ∈ S, d j x ∈ ball n := by
  have hc : IsCompact (⋃ j, d j '' S) := isCompact_iUnion fun j ↦ hS.image_of_continuousOn (hd j)
  have hcov : (⋃ j, d j '' S) ⊆ ⋃ n, ball n := fun v _ ↦ mem_iUnion.mpr (hex v)
  obtain ⟨n, hn⟩ := hc.elim_directed_cover ball ho hcov
    (fun i j ↦ ⟨max i j, hm (le_max_left i j), hm (le_max_right i j)⟩)
  exact ⟨n, fun j x hx ↦ hn (mem_iUnion.mpr ⟨j, x, hx, rfl⟩)⟩

#print axioms common_witness_bound

end CompactLocalization
