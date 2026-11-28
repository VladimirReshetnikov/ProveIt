import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Compactness.Compact

/-! Finite orbits of compactly supported locally constant functions. -/
namespace CompactLocalization

open Set Filter
open scoped Topology

/-- A compact group acts through finitely many translates of a compactly
supported locally constant test. The action space can be noncompact and
the coefficient type needs no topology. Local constancy is expressed by
openness of the fibres. -/
theorem finite_pullback_orbit {G X V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [Zero V] (f : X → V)
    (hf : ∀ v : V, IsOpen (f ⁻¹' {v})) (hs : IsCompact (Function.support f)) :
    (Set.range (fun a : G ↦ fun x : X ↦ f (a • x))).Finite := by
  classical
  let D := {p : G × X | f (p.1 • p.2) = f p.2}
  have hopen : IsOpen D := by
    have hd : D = ⋃ v : V, (fun p : G × X ↦ p.1 • p.2) ⁻¹' (f ⁻¹' {v}) ∩
        Prod.snd ⁻¹' (f ⁻¹' {v}) := by
      ext p
      simp only [D, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun he ↦ ⟨_, he, rfl⟩, fun ⟨_, ha, hb⟩ ↦ ha.trans hb.symm⟩
    rw [hd]
    exact isOpen_iUnion fun v ↦ ((hf v).preimage continuous_smul).inter ((hf v).preimage continuous_snd)
  have hone : ({1} : Set G) ×ˢ Function.support f ⊆ D := by
    rintro ⟨a, x⟩ ⟨ha, _⟩
    have ha1 : a = 1 := ha
    change f (a • x) = f x
    simp [ha1]
  obtain ⟨U, W, hU, _, hmem, hsW, hD⟩ := generalized_tube_lemma isCompact_singleton hs hopen hone
  have h1 : (1 : G) ∈ U := hmem (mem_singleton _)
  have heq (a : G) (ha : a ∈ U) {x : X} (hx : f x ≠ 0) : f (a • x) = f x :=
    hD (show (a,x) ∈ U ×ˢ W from ⟨ha, hsW hx⟩)
  let N := U ∩ (fun a : G ↦ a⁻¹) ⁻¹' U
  have hN : IsOpen N := hU.inter (hU.preimage continuous_inv)
  have hN1 : (1 : G) ∈ N := ⟨h1, by simpa using h1⟩
  have hfix {a : G} (ha : a ∈ N) (x : X) : f (a • x) = f x := by
    by_cases hx : f x ≠ 0
    · exact heq a ha.1 hx
    by_cases hy : f (a • x) ≠ 0
    · simpa only [inv_smul_smul] using (heq a⁻¹ ha.2 hy).symm
    · exact (not_ne_iff.mp hy).trans (not_ne_iff.mp hx).symm
  let U' (b : G) := (fun a : G ↦ a * b⁻¹) ⁻¹' N
  have hopen' (b : G) : IsOpen (U' b) := hN.preimage (continuous_id.mul continuous_const)
  have hall : (Set.univ : Set G) ⊆ ⋃ b, U' b := by
    intro b _
    exact mem_iUnion.mpr ⟨b, by simpa only [U', mem_preimage, mul_inv_cancel] using hN1⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U' hopen' hall
  refine (J.finite_toSet.image (fun a : G ↦ fun x : X ↦ f (a • x))).subset ?_
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp (hJ (mem_univ a))
  refine ⟨b, hb, funext fun x ↦ ?_⟩
  simpa only [mul_smul, inv_smul_smul] using (hfix hab (b • x)).symm

end CompactLocalization
