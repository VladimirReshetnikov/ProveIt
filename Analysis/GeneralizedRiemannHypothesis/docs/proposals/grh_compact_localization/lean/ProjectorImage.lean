import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Separation.Hausdorff

/-! The incidence relation of a pair of primary subspaces can be tested by two
matrix equations. This avoids constructing the topology on a Grassmannian. -/
namespace CompactLocalization
open Set Function

/-- The images of idempotent endomorphisms agree exactly when each fixes the
image of the other. The statement works even for endomorphisms of sets. -/
theorem range_eq_iff_fixes {X : Type*} (p q : X → X)
    (hp : ∀ x, p (p x) = p x) (hq : ∀ x, q (q x) = q x) :
    range p = range q ↔ (∀ x, p (q x) = q x) ∧ (∀ x, q (p x) = p x) := by
  constructor
  · intro h
    constructor
    · intro x
      obtain ⟨y, hy⟩ := h.ge (mem_range_self x : q x ∈ range q)
      simpa [← hy] using hp y
    · intro x
      obtain ⟨y, hy⟩ := h.le (mem_range_self x : p x ∈ range p)
      simpa [← hy] using hq y
  · rintro ⟨h₁, h₂⟩
    exact Subset.antisymm (fun _ ⟨x, hx⟩ ↦ ⟨p x, (h₂ x).trans hx⟩)
      (fun _ ⟨x, hx⟩ ↦ ⟨q x, (h₁ x).trans hx⟩)

/-- The relation used in the support-separation argument is closed. Apply this
to the continuous matrices e(y) and k ε k⁻¹ on the product GL × C. -/
theorem isClosed_projector_incidence {X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [T2Space M] [Mul M] [ContinuousMul M]
    (f g : X → M) (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | f x * g x = g x ∧ g x * f x = f x} :=
  (isClosed_eq (hf.mul hg) hg).inter (isClosed_eq (hg.mul hf) hf)

#print axioms range_eq_iff_fixes
#print axioms isClosed_projector_incidence
end CompactLocalization
