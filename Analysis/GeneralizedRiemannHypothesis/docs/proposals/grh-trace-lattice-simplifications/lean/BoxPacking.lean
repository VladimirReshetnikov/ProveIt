import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr

/-! The injectivity step for the adapted rectangular box, in orthonormal
coordinates. A difference of two box points has coordinate bounds
n * |x i|² < λᵢ². The last nonzero coordinate j detects the first
successive-minimum obstruction that excludes the difference. -/

namespace TraceLattice
open Finset

theorem adaptedBox_shorter {n : ℕ} (j : Fin n) (x radii : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ radii i) (mono : Monotone radii)
    (sides : ∀ i, (n : ℝ) * (x i)^2 < (radii i)^2)
    (tail : ∀ i, j < i → x i = 0) :
    ∑ i, (x i)^2 < (radii j)^2 := by
  have npos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have jj : 0 < (radii j)^2 :=
    lt_of_le_of_lt (mul_nonneg npos.le (sq_nonneg _)) (sides j)
  have bound (i : Fin n) : (n : ℝ) * (x i)^2 < (radii j)^2 := by
    by_cases le : i ≤ j
    · exact lt_of_lt_of_le (sides i) (pow_le_pow_left₀ (nonneg i) (mono le) 2)
    · simp [tail i (lt_of_not_ge le), jj]
  have strict : ∑ i : Fin n, (n : ℝ) * (x i)^2 < ∑ _i : Fin n, (radii j)^2 :=
    Finset.sum_lt_sum (fun i _ ↦ (bound i).le) ⟨j, Finset.mem_univ _, bound j⟩
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at strict
  exact (mul_lt_mul_iff_right₀ npos).mp strict

/-- Given the flag lower bound on lattice vectors with last nonzero
coordinate j, different points of the half-open box cannot be congruent. -/
theorem adaptedBox_no_collision {n : ℕ} (j : Fin n) (x radii : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ radii i) (mono : Monotone radii)
    (sides : ∀ i, (n : ℝ) * (x i)^2 < (radii i)^2)
    (tail : ∀ i, j < i → x i = 0)
    (minimum_at_j : (radii j)^2 ≤ ∑ i, (x i)^2) : False :=
  (not_lt_of_ge minimum_at_j) (adaptedBox_shorter j x radii nonneg mono sides tail)

#print axioms adaptedBox_shorter
#print axioms adaptedBox_no_collision
end TraceLattice
