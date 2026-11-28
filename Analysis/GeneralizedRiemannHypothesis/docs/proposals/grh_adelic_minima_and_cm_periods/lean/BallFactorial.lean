import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Ring

/-! An integral form of h! ≤ ((h+1)/2)^h. Reversal pairs the factors
j+1 and h-j, whose sum is independent of j. -/

namespace DyadicMinima
open Finset

theorem factorial_bound (h : ℕ) : 2^h * h.factorial ≤ (h+1)^h := by
  let f (j : ℕ) := 2 * (j + 1)
  have prod_f : ∏ j ∈ range h, f j = 2^h * h.factorial := by
    simp [f, prod_mul_distrib, prod_range_add_one_eq_factorial]
  have pair (j : ℕ) (hj : j ∈ range h) :
      f j * f (h - 1 - j) ≤ (h+1)^2 := by
    set a := j + 1
    set b := h - 1 - j + 1
    have hsum : a + b = h + 1 := by
      have hj' := mem_range.mp hj
      dsimp [a, b]
      omega
    change (2*a) * (2*b) ≤ _
    calc (2*a) * (2*b) = 4*a*b := by ring
         _ ≤ (a+b)^2 := four_mul_le_sq_add a b
         _ = _ := by rw [hsum]
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc (2^h * h.factorial)^2
        = (∏ j ∈ range h, f j) * ∏ j ∈ range h, f (h - 1 - j) := by
          rw [prod_range_reflect f, prod_f, pow_two]
    _ = ∏ j ∈ range h, f j * f (h-1-j) := (prod_mul_distrib).symm
    _ ≤ ∏ _j ∈ range h, (h+1)^2 := prod_le_prod₀ (by intros; exact Nat.zero_le _) pair
    _ = ((h+1)^h)^2 := by simp [← pow_mul, Nat.mul_comm]

#print axioms factorial_bound
end DyadicMinima
