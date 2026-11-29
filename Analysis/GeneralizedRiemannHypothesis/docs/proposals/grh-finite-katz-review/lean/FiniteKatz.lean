import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite return of powers modulo n replaces the asymptotic step in the
one-curve Katz bound. Everything in this file is independent of the CM input. -/

namespace FiniteKatz

/-- Two of the first n+1 powers of q differ by a positive multiple of n. -/
theorem exists_power_return {q n : ℕ} (hq : 1 < q) (hn : 0 < n) :
    ∃ i j k : ℕ, i < j ∧ j ≤ n ∧ 0 < k ∧ q ^ j = q ^ i + n * k := by
  let f (i : Fin (n+1)) : Fin n := ⟨q ^ i.val % n, Nat.mod_lt _ hn⟩
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨i,j,hij,hijmod⟩ : ∃ i j : Fin (n+1), i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,b,h,heq⟩
    · exact ⟨b,a,h,heq.symm⟩
  have hpow : q ^ i.val < q ^ j.val := pow_lt_pow_right₀ hq hij
  have hmod : q ^ i.val ≡ q ^ j.val [MOD n] := congrArg Fin.val hijmod
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hpow.le).mp hmod
  refine ⟨i.val,j.val,k,hij,by omega,?_,by omega⟩
  by_contra! h
  have : k = 0 := Nat.eq_zero_of_le_zero h
  simp [this] at hk
  omega

/-- A superadditive sequence that is affine on q-powers is bounded above
by its slope times n at every positive n. The intercept may have either sign. -/
theorem le_slope_of_superadditive {q n : ℕ} (hq : 1 < q) (hn : 0 < n)
    (v : ℕ → ℝ) (slope offset : ℝ)
    (hadd : ∀ a b, v a + v b ≤ v (a+b))
    (hpow : ∀ i, v (q^i) = slope * (q^i : ℕ) + offset) :
    v n ≤ slope * n := by
  obtain ⟨i,j,k,_,_,hk,hreturn⟩ := exists_power_return hq hn
  have hiter (m : ℕ) : v (q^i) + m * v n ≤ v (q^i + n*m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      calc _ = (v (q^i) + m * v n) + v n := by ring
           _ ≤ v (q^i + n*m) + v n := add_le_add_left ih _
           _ ≤ _ := by simpa only [Nat.mul_succ, Nat.add_assoc] using hadd (q^i+n*m) n
  have h := hiter k
  rw [← hreturn,hpow,hpow] at h
  have hreal : ((q^j : ℕ) : ℝ) = (q^i : ℕ) + (n : ℝ)*k := by exact_mod_cast hreturn
  rw [hreal] at h
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  exact (mul_le_mul_iff_right₀ hk').mp (by linarith)

/-- The multiplicative form is directly applicable to maximum absolute jet
values. The common leading factor cancels. No uniform upper bound on c
and no asymptotic condition on the subsequence is imposed. -/
theorem pow_le_of_submultiplicative {q : ℕ} (hq : 1 < q)
    (c : ℕ → ℝ) {b scale : ℝ} (hb : 0 < b) (hscale : 0 < scale)
    (hc : ∀ n, 0 ≤ c n) (hc0 : c 0 = 1)
    (hmul : ∀ m n, c (m+n) ≤ c m * c n)
    (hpow : ∀ i, c (q^i) = scale * b^(q^i)) (n : ℕ) :
    b ^ n ≤ c n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp [hc0]
  obtain ⟨i,j,k,_,_,hk,hreturn⟩ := exists_power_return hq hn
  have hiter (m : ℕ) : c (q^i+n*m) ≤ c (q^i) * c n ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc c (q^i+n*(m+1)) = c ((q^i+n*m)+n) := by rw [Nat.mul_succ, Nat.add_assoc]
           _ ≤ c (q^i+n*m) * c n := hmul _ _
           _ ≤ (c (q^i)*c n^m)*c n := mul_le_mul_of_nonneg_right ih (hc n)
           _ = c (q^i)*c n^(m+1) := by rw [pow_succ, mul_assoc]
  have h := hiter k
  rw [← hreturn, hpow, hpow, hreturn, pow_add, pow_mul, ← mul_assoc] at h
  have hp : 0 < scale * b^(q^i) := mul_pos hscale (pow_pos hb _)
  exact le_of_pow_le_pow_left₀ hk.ne' (hc n) ((mul_le_mul_iff_right₀ hp).mp h)

#print axioms exists_power_return
#print axioms le_slope_of_superadditive
#print axioms pow_le_of_submultiplicative

end FiniteKatz
