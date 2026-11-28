import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Card

/-! Apply the restricted endomorphism theorem to a uniformizer at a squared common modulus. -/
namespace ResidueRank
variable {R A : Type*} [Ring R] [AddCommGroup A] [Module R A] [Finite A]

theorem card_cokernel (f : A →ₗ[R] A) :
    Nat.card (A ⧸ LinearMap.range f) = Nat.card (LinearMap.ker f) := by
  have hk := (LinearMap.ker f).card_eq_card_quotient_mul_card
  have hr := (LinearMap.range f).card_eq_card_quotient_mul_card
  rw [Nat.card_congr f.quotKerEquivRange.toEquiv] at hk
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hr.symm.trans (hk.trans (Nat.mul_comm _ _)))

theorem card_residue_of_ker_le (f : A →ₗ[R] A) (M : Submodule R A)
    (hstable : ∀ x ∈ M, f x ∈ M) (hker : LinearMap.ker f ≤ M) :
    let g : M →ₗ[R] M := (f.domRestrict M).codRestrict M fun x => hstable x x.property
    Nat.card (M ⧸ LinearMap.range g) = Nat.card (LinearMap.ker f) := by
  intro g
  rw [card_cokernel]
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨x.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩
      invFun := fun x => ⟨⟨x.1, hker x.2⟩, LinearMap.mem_ker.mpr (Subtype.ext x.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

#print axioms ResidueRank.card_residue_of_ker_le
end ResidueRank
