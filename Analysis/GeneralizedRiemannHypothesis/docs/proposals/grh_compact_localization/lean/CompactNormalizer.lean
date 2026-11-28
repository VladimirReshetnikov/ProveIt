import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Compactness.Compact

/-! A compact group of conjugations admits invariant arbitrarily small open subgroups.
The proof works in any topological group for which a suitable initial subgroup is given. -/
open Set Topology
namespace CompactLocalization

variable {G : Type*} [Group G]

/-- The intersection of all conjugates of J by elements of H. -/
def relativeCore (H J : Subgroup G) : Subgroup G :=
  ⨅ h : H, J.comap (MulAut.conj (h : G)).toMonoidHom

theorem mem_relativeCore {H J : Subgroup G} {x : G} :
    x ∈ relativeCore H J ↔ ∀ h : H, (h : G) * x * (h : G)⁻¹ ∈ J := by
  simp [relativeCore, Subgroup.mem_iInf, MulAut.conj_apply]

theorem relativeCore_le (H J : Subgroup G) : relativeCore H J ≤ J := by
  intro x hx
  simpa using mem_relativeCore.mp hx (1 : H)

theorem relativeCore_normalized (H J : Subgroup G) :
    H ≤ Subgroup.normalizer (relativeCore H J : Set G) := by
  intro h hh
  let g : H := ⟨h, hh⟩
  rw [Subgroup.mem_set_normalizer_iff]
  intro x
  change x ∈ relativeCore H J ↔ h * x * h⁻¹ ∈ relativeCore H J
  constructor
  · intro hx
    apply mem_relativeCore.mpr
    intro k
    simpa [g, mul_assoc] using mem_relativeCore.mp hx (k * g)
  · intro hx
    apply mem_relativeCore.mpr
    intro k
    simpa [g, mul_assoc] using mem_relativeCore.mp hx (k * g⁻¹)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- If H is compact and J is open, the relative core is open, even when H does not
normalize J. Compactness is used on the first factor of H × {1}. -/
theorem relativeCore_isOpen (H J : Subgroup G) (hH : IsCompact (H : Set G))
    (hJ : IsOpen (J : Set G)) : IsOpen (relativeCore H J : Set G) := by
  let f (p : G × G) := p.1 * p.2 * p.1⁻¹
  have hf : Continuous f := (continuous_fst.mul continuous_snd).mul continuous_fst.inv
  have hsub : (H : Set G) ×ˢ ({1} : Set G) ⊆ f ⁻¹' (J : Set G) := by
    rintro ⟨h, x⟩ ⟨_, hx⟩
    obtain rfl : x = 1 := hx
    simp [f]
  obtain ⟨U, V, _, hV, hHU, h1V, hUV⟩ :=
    generalized_tube_lemma hH isCompact_singleton (hJ.preimage hf) hsub
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  refine Filter.mem_of_superset (hV.mem_nhds (h1V (Set.mem_singleton 1))) ?_
  intro x hx
  exact mem_relativeCore.mpr (fun h ↦ hUV (show ((h : G), x) ∈ U ×ˢ V from ⟨hHU h.2, hx⟩))

/-- The core stays compact when the initial subgroup is compact open. -/
theorem relativeCore_isCompact (H J : Subgroup G) (hH : IsCompact (H : Set G))
    (hJo : IsOpen (J : Set G)) (hJc : IsCompact (J : Set G)) :
    IsCompact (relativeCore H J : Set G) :=
  hJc.of_isClosed_subset ((relativeCore H J).isClosed_of_isOpen (relativeCore_isOpen H J hH hJo))
    (relativeCore_le H J)

/-- Choose a subgroup inside K, normalized by H, whose translates of the base plane
miss the compact support D. E(k,y) encodes the closed relation W(y) = k W₀. -/
theorem exists_normalized_subgroup_avoiding {L X : Type*} [Group L] [TopologicalSpace L]
    [NonarchimedeanGroup L] [TopologicalSpace X] (H K : Subgroup L)
    (hH : IsCompact (H : Set L)) (hK : IsOpen (K : Set L)) (hKc : IsCompact (K : Set L))
    {D : Set X} (hD : IsCompact D) {E : Set (L × X)} (hE : IsClosed E)
    (hbase : ∀ y ∈ D, ((1 : L), y) ∉ E) :
    ∃ J : Subgroup L, IsOpen (J : Set L) ∧ IsCompact (J : Set L) ∧ J ≤ K ∧
      H ≤ Subgroup.normalizer (J : Set L) ∧ ∀ k ∈ J, ∀ y ∈ D, (k, y) ∉ E := by
  have hsub : ({1} : Set L) ×ˢ D ⊆ Eᶜ := by
    rintro ⟨k, y⟩ ⟨hk, hy⟩
    obtain rfl : k = 1 := hk
    exact hbase y hy
  obtain ⟨U, V, hU, _, h1U, hDV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hD hE.isOpen_compl hsub
  have hn : U ∩ (K : Set L) ∈ 𝓝 (1 : L) :=
    (hU.inter hK).mem_nhds ⟨h1U (Set.mem_singleton 1), K.one_mem⟩
  obtain ⟨J, hJ⟩ := NonarchimedeanGroup.is_nonarchimedean _ hn
  let S := relativeCore H J.toSubgroup
  have hSo : IsOpen (S : Set L) := relativeCore_isOpen _ _ hH J.isOpen
  have hSK : S ≤ K := fun x hx ↦ (hJ (relativeCore_le H _ hx)).2
  refine ⟨S, hSo, hKc.of_isClosed_subset (S.isClosed_of_isOpen hSo) hSK, hSK,
    relativeCore_normalized _ _, ?_⟩
  exact fun k hk y hy ↦ hUV (show (k, y) ∈ U ×ˢ V from
    ⟨(hJ (relativeCore_le H _ hk)).1, hDV hy⟩)

#print axioms exists_normalized_subgroup_avoiding
#print axioms relativeCore_normalized
#print axioms relativeCore_isOpen
#print axioms relativeCore_isCompact
end CompactLocalization
