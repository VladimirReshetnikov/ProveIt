import Mathlib.Topology.Separation.Regular

/-! A relative clopen cut on a compact carrier is induced by an ambient clopen cut.
Multiplication of the original test by the ambient indicator preserves its compact support. -/

namespace CompactLocalization
open Set

theorem lift_cut_on_compact_carrier {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ZeroDimensionalSpace Y] {K : Set Y} (hk : IsCompact K) (B : Set K) (hb : IsClopen B) :
    ∃ V : Set Y, IsClopen V ∧ ∀ z : K, z.val ∈ V ↔ z ∈ B := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let pos := (Subtype.val : K → Y) '' B
  let neg := (Subtype.val : K → Y) '' Bᶜ
  have hp : IsCompact pos := hb.isClosed.isCompact.image continuous_subtype_val
  have hn : IsClosed neg := (hb.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have sep : pos ⊆ negᶜ := by
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
    exact hz ((Subtype.ext he : z = y) ▸ hy)
  choose U hU using fun z : pos ↦ exists_isClopen_mem_of_isOpen hn.isOpen_compl (sep z.property)
  have cover : pos ⊆ ⋃ z, U z := fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,(hU ⟨z,hz⟩).2.1⟩
  obtain ⟨I, hI⟩ := hp.elim_finite_subcover U (fun z ↦ (hU z).1.isOpen) cover
  refine ⟨⋃ i ∈ I, U i, I.finite_toSet.isClopen_biUnion (fun i _ ↦ (hU i).1),fun z ↦ ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨_,hu⟩ := mem_iUnion.mp hi
    by_contra hnot
    exact (hU i).2.2 hu ⟨z,hnot,rfl⟩
  · exact fun hz ↦ hI ⟨z,hz,rfl⟩

#print axioms lift_cut_on_compact_carrier
end CompactLocalization
