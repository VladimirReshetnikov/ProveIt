import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.Finiteness
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Subspaces above a fixed subspace after projection along one line -/
namespace HallGaussian

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Every lift to V × k whose vertical kernel is nonzero is the full inverse
image of its projection. -/
theorem cylinder_of_vertical {W : Submodule k (V × k)} {t : k}
    (ht : t ≠ 0) (hw : ((0 : V), t) ∈ W) :
    W = (W.map (LinearMap.fst k V k)).prod ⊤ := by
  have vert (s : k) : ((0 : V), s) ∈ W := by
    simpa [smul_eq_mul, ht] using W.smul_mem (s / t) hw
  ext ⟨v,s⟩
  constructor
  · intro h
    exact ⟨⟨(v,s),h,rfl⟩,Submodule.mem_top⟩
  · rintro ⟨⟨⟨a,b⟩,hab,hav⟩,-⟩
    change a = v at hav
    subst v
    simpa using W.add_mem hab (vert (s-b))

/-- Otherwise the lift over U is the graph of a unique linear functional on U. -/
theorem existsUnique_graph {W : Submodule k (V × k)} {U : Submodule k V}
    (proj : W.map (LinearMap.fst k V k) = U)
    (vertical : ∀ t : k, ((0 : V),t) ∈ W → t = 0) :
    ∃! f : U →ₗ[k] k, (LinearPMap.mk U f).graph = W := by
  subst U
  have uniqueVertical (x : V × k) (hx : x ∈ W) (hz : x.1 = 0) : x.2 = 0 := by
    obtain ⟨a,t⟩ := x
    change a = 0 at hz
    subst a
    exact vertical _ hx
  have hgraph := W.toLinearPMap_graph_eq uniqueVertical
  refine ⟨W.toLinearPMap.toFun, hgraph, ?_⟩
  intro f hf
  have eqP : LinearPMap.mk (W.map (LinearMap.fst k V k)) f = W.toLinearPMap :=
    LinearPMap.eq_of_eq_graph (hf.trans hgraph.symm)
  exact LinearMap.ext fun x ↦ by
    have hmem : ((x : V),f x) ∈ W.toLinearPMap.graph := by
      rw [← eqP]
      exact (LinearPMap.mk _ f).mem_graph x
    exact (LinearPMap.image_iff x.2).mpr hmem

/-- The graph choices over U number Q^dim U. -/
theorem count_graph_choices (U : Submodule k V) [Module.Finite k U] :
    Nat.card (U →ₗ[k] k) = (Nat.card k) ^ Module.finrank k U := by
  rw [Module.natCard_eq_pow_finrank (K := k), Module.finrank_linearMap_self]

/-- Subspaces above U are indexed by one full cylinder and one graph for each
linear functional on U. -/
noncomputable def projectionFibre (U : Submodule k V) :
    Option (U →ₗ[k] k) ≃ { W : Submodule k (V × k) // W.map (LinearMap.fst k V k) = U } := by
  classical
  let lift : Option (U →ₗ[k] k) →
      { W : Submodule k (V × k) // W.map (LinearMap.fst k V k) = U }
    | none => ⟨U.prod ⊤, Submodule.prod_map_fst ..⟩
    | some f => ⟨(LinearPMap.mk U f).graph, LinearPMap.graph_map_fst_eq_domain ..⟩
  have apart (f : U →ₗ[k] k) : U.prod ⊤ ≠ (LinearPMap.mk U f).graph := by
    intro eq
    have hm : ((0 : V), (1 : k)) ∈ (LinearPMap.mk U f).graph :=
      eq ▸ (show ((0 : V), (1 : k)) ∈ U.prod ⊤ from ⟨U.zero_mem,Submodule.mem_top⟩)
    have hx := (LinearPMap.image_iff (f := LinearPMap.mk U f) U.zero_mem).2 hm
    change (1 : k) = f 0 at hx
    simp at hx
  refine Equiv.ofBijective lift ⟨?_,?_⟩
  · intro a b h
    have eq := congrArg Subtype.val h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some g => exact ((apart g) eq).elim
    | some f =>
      cases b with
      | none => exact ((apart f) eq.symm).elim
      | some g =>
        congr 1
        ext x
        change (LinearPMap.mk U f).graph = (LinearPMap.mk U g).graph at eq
        have mem : ((x : V),f x) ∈ (LinearPMap.mk U g).graph :=
          eq ▸ (LinearPMap.mk U f).mem_graph x
        exact (LinearPMap.image_iff x.2).2 mem
  · rintro ⟨W,hW⟩
    by_cases vert : ∀ t : k, ((0 : V),t) ∈ W → t = 0
    · obtain ⟨f,hf,-⟩ := existsUnique_graph hW vert
      exact ⟨some f, Subtype.ext hf⟩
    · push Not at vert
      obtain ⟨t,ht,hn⟩ := vert
      exact ⟨none, Subtype.ext ((cylinder_of_vertical hn ht).trans (by rw [hW])).symm⟩

/-- Exact cardinality of the fibre of the map W ↦ pr_V(W). -/
theorem count_projection_fibre (U : Submodule k V) [Finite k] [Module.Finite k U] :
    Nat.card { W : Submodule k (V × k) // W.map (LinearMap.fst k V k) = U } =
      (Nat.card k) ^ Module.finrank k U + 1 := by
  let : Finite U := Module.finite_of_finite k
  let : Finite (U →ₗ[k] k) := Module.finite_of_finite k
  rw [← Nat.card_congr (projectionFibre U), Finite.card_option, count_graph_choices]

end HallGaussian
