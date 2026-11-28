import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Monoid.Basic

/-!
# Consecutive factors in the submodule zeta estimate

Keep the exponent of the rank-one factor at each step of
`New.Filling.submoduleZeta_prod_le`. The argument works in any
preordered commutative monoid whose multiplication is monotone.
-/

namespace ConsecutiveZeta

variable {C : Type*} [CommMonoid C] [Preorder C] [MulLeftMono C]

/-- Iterating the rank-one extension estimate without lowering its zeta exponent. -/
theorem bound (Z : ℕ → ℕ → C) (ζ : ℕ → C)
    (zero_rank : ∀ s, Z 0 s ≤ 1)
    (step : ∀ r s, Z (r + 1) (s + 1) ≤ ζ (s + 1) * Z r s)
    (rank offset : ℕ) :
    Z rank (rank + offset) ≤ ∏ j ∈ Finset.range rank, ζ (j + offset + 1) := by
  induction rank with
  | zero => simpa using zero_rank offset
  | succ r ih =>
    rw [Finset.prod_range_succ_comm, Nat.succ_add]
    exact (step r (r + offset)).trans (mul_le_mul_right ih _)

end ConsecutiveZeta

#print axioms ConsecutiveZeta.bound
