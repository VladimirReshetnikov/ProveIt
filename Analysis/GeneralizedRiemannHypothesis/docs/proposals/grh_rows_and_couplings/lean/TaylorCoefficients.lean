import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
namespace TaylorCoefficients
open Finset
variable {I J R : Type*} [Fintype I] [CommSemiring R]
theorem factorial_times_translation (S : Finset J) (b : I → ℕ)
    (n : J → I → ℕ) (H : J → R) :
    (∏ i, ((b i).factorial : R)) *
        ∑ k ∈ S, H k * ∏ i, (((n k i).choose (b i)) : R) =
    ∑ k ∈ S, H k * ∏ i, (((n k i).descFactorial (b i)) : R) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  calc
    _ = H k * ((∏ i, ((b i).factorial : R)) *
        ∏ i, (((n k i).choose (b i)) : R)) := by ring
    _ = _ := by simp [Nat.descFactorial_eq_factorial_mul_choose, prod_mul_distrib]
#print axioms factorial_times_translation
end TaylorCoefficients
