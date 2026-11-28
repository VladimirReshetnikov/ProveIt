import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Subtype
import Mathlib.Tactic.Abel

/-! A uniform graph-lift count for a split restriction map in any finite
abelian group.  In the block-extension application X = Hom_k(B,A),
G = Hom_k(V,A), restriction is to V ⊆ B, a complement supplies the section,
and defect Λ = Λ b - a Λ.  This argument does not require defect to be
injective, surjective, or additive. -/
namespace GreenGraph

variable {X G : Type*} [AddCommGroup X] [AddCommGroup G]
variable (res : X →+ G) (sec : G → X) (hsec : ∀ v, res (sec v) = v) (defect : G → G)

/-- A block extension together with a graph it stabilizes is encoded by a
single unrestricted extension.  The component in the kernel of restriction
is preserved in both directions. -/
def graphLiftEquiv : X ≃ (Σ x : X, {v : G // res x = defect v}) where
  toFun x :=
    ⟨x - sec (res x) + sec (defect (res x)), res x, by simp [hsec]⟩
  invFun p := p.1 - sec (defect p.2.val) + sec p.2.val
  left_inv x := by dsimp; abel
  right_inv := by
    rintro ⟨x, v, hv⟩
    have h : res (x - sec (defect v) + sec v) = v := by simp [hsec, hv]
    have hx : x - sec (defect v) + sec v - sec (res (x - sec (defect v) + sec v)) +
        sec (defect (res (x - sec (defect v) + sec v))) = x := by rw [h]; abel
    apply Sigma.ext hx
    exact (Subtype.heq_iff_coe_eq (fun _ => by dsimp; rw [hx])).2 h

include hsec in
theorem sum_graph_lift_counts [Fintype X] [Fintype G] [DecidableEq G] :
    ∑ x : X, Fintype.card {v : G // res x = defect v} = Fintype.card X := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (graphLiftEquiv res sec hsec defect).symm

/-- Specialization to the graph of a linear map over a given stable
subspace V. The endomorphism b is the restriction to V, and a the action
on the extension's kernel. The graph-stability equation in block coordinates
is X|V = λ ∘ b - a ∘ λ. -/
noncomputable def blockGraphEquiv {k A B : Type*} [Field k]
    [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B]
    (V W : Submodule k B) (hVW : IsCompl V W)
    (a : Module.End k A) (b : Module.End k V) :
    (B →ₗ[k] A) ≃ Σ x : B →ₗ[k] A,
      {f : V →ₗ[k] A // x.comp V.subtype = f.comp b - a.comp f} := by
  let ρ : (B →ₗ[k] A) →+ (V →ₗ[k] A) :=
    { toFun := fun x => x.comp V.subtype
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact graphLiftEquiv ρ (fun f => LinearMap.ofIsCompl hVW f 0)
    (fun f => LinearMap.ext fun v => LinearMap.ofIsCompl_apply_left hVW v)
    (fun f => f.comp b - a.comp f)

#print axioms sum_graph_lift_counts
#print axioms blockGraphEquiv

end GreenGraph
