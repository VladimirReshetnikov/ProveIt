import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Blocking the real successive lengths in consecutive runs of [E:Q] terms.
The hypothesis "short" is supplied by dimension counting over E in the paper. -/
open Finset
namespace TraceLattice

theorem product_of_short_vectors {lengths selected : ℕ → ℝ} (d s : ℕ)
    (ordered : Monotone lengths) (hpos : ∀ i, 0 ≤ lengths i)
    (hnonneg : ∀ i, 0 ≤ selected i) (short : ∀ i, selected i ≤ lengths (d*i)) :
    (∏ i ∈ range s, selected i)^d ≤ ∏ j ∈ range (d*s), lengths j := by
  induction s with
  | zero => simp
  | succ s ih =>
    have block : (selected s)^d ≤ ∏ j ∈ range d, lengths (d*s+j) := by
      calc
        _ = ∏ _j ∈ range d, selected s := by simp
        _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ hnonneg s)
          (fun j _ ↦ (short s).trans (ordered (Nat.le_add_right _ _)))
    rw [prod_range_succ, mul_pow, Nat.mul_succ, prod_range_add]
    exact mul_le_mul ih block (pow_nonneg (hnonneg s) d)
      (prod_nonneg fun i _ ↦ hpos i)

#print axioms product_of_short_vectors
end TraceLattice
