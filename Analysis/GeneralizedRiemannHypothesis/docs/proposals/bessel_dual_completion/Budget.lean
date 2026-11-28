import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Two numerical bounds for the explicit hyperbolic completion. -/
namespace StationaryBudget

/-- With k = n - 1, the bound removes the exponential constant from the
coordinate estimate. Its largest ratio occurs at k = 3 and k = 4. -/
theorem four_pow_le_factorial_budget (k : ℕ) :
    4 ^ (k+1) ≤ 44 * k.factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k < 3
    · have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases h with rfl | rfl | rfl <;> decide
    · have h4 : 4 ≤ k+1 := by omega
      rw [Nat.factorial_succ, pow_succ]
      calc
        4 ^ (k+1) * 4 ≤ (44*k.factorial)*4 := Nat.mul_le_mul_right _ ih
        _ ≤ (44*k.factorial)*(k+1) := Nat.mul_le_mul_left _ h4
        _ = 44*((k+1)*k.factorial) := by ac_rfl

/-- On an odd diagonal of the factorial-product array, the smallest entry
is its central pair. The statement uses n = k+1, avoiding truncated subtraction. -/
theorem balanced_factorials (k i j : ℕ) (h : i+j=2*k+1) :
    k.factorial * (k+1).factorial ≤ i.factorial*j.factorial := by
  have aux (a b : ℕ) (ha : a ≤ k) (hab : a+b=2*k+1) :
      k.factorial * (k+1).factorial ≤ a.factorial*b.factorial := by
    set u := k-a with hu
    have ha' : a+u=k := by omega
    have hb' : k+1+u=b := by omega
    have hm := Nat.ascFactorial_le u (show a+1 ≤ (k+1)+1 by omega)
    calc
      _ = (a.factorial*(a+1).ascFactorial u)*(k+1).factorial := by
        rw [Nat.factorial_mul_ascFactorial, ha']
      _ = (a.factorial*(k+1).factorial)*(a+1).ascFactorial u := by ac_rfl
      _ ≤ (a.factorial*(k+1).factorial)*((k+1)+1).ascFactorial u :=
        Nat.mul_le_mul_left _ hm
      _ = a.factorial*b.factorial := by
        rw [Nat.mul_assoc, Nat.factorial_mul_ascFactorial, hb']
  by_cases hi : i ≤ k
  · exact aux i j hi h
  · rw [Nat.mul_comm i.factorial]
    exact aux j i (by omega) (by omega)

/-- The last absorption in the ordinary operator norm bound, in the original
Bessel rank and size parameters. -/
theorem ordinary_norm_budget {b : ℝ} (hb : 8 ≤ b) {n : ℕ} (hn : 0 < n) :
    1 + 11 * b^(4*n-2) ≤ b^(4*n) := by
  have hb1 : 1 ≤ b := by linarith
  have hlow : 1 ≤ b^(4*n-2) := one_le_pow₀ hb1
  have hsq : 12 ≤ b^2 := by nlinarith [sq_nonneg (b-8)]
  have hpow : (4*n-2)+2=4*n := by omega
  rw [← hpow, pow_add]
  simpa only [hpow] using (show 1 + 11*b^(4*n-2) ≤ b^(4*n-2)*b^2 by
    nlinarith [mul_nonneg (show 0 ≤ b^(4*n-2) by linarith) (sub_nonneg.2 hsq)])

/-- An exponential coefficient bound suffices for the original caller even
without the factorial improvement. -/
theorem short_completion_budget {b : ℝ} (hb : 8 ≤ b) {n : ℕ} (hn : 0 < n) :
    1 + 4^(n-1) * b^(4*n-2) ≤ b^(5*n-2) := by
  have hsub : n-1+(4*n-2)=5*n-3 := by omega
  have hstep : 5*n-3+1=5*n-2 := by omega
  have hfour : (4:ℝ)^(n-1) ≤ b^(n-1) :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hlow : 1 ≤ b^(5*n-3) := one_le_pow₀ (by linarith)
  calc
    _ ≤ 1 + b^(n-1)*b^(4*n-2) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hfour (pow_nonneg (by linarith : 0 ≤ b) _))
    _ = 1 + b^(5*n-3) := by rw [← pow_add, hsub]
    _ ≤ b^(5*n-3)*b := by
      nlinarith [mul_nonneg (show 0 ≤ b^(5*n-3) by linarith) (show 0 ≤ b-2 by linarith)]
    _ = _ := by rw [← pow_succ, hstep]

end StationaryBudget
