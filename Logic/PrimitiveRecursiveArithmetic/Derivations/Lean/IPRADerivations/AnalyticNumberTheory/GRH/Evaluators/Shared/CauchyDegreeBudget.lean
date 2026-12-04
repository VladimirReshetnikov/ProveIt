import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.FiniteCauchyApproximation
import Mathlib.Data.Nat.Log

/-!
# An explicit degree budget for a nearly tangent inner disk

The logarithm in the degree is the integer binary logarithm. No real
logarithm or unbounded search is needed to compute the budget.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CauchyDegreeBudget

/-- Number of retained Taylor coefficients for a target value error of
at most (2^{-k}/2). -/
def terms (M ν k : ℕ) : ℕ :=
  ν*(k+(Nat.log 2 (2*M*ν)).succ)

theorem pow_block_le_half {ρ : ℝ} {ν : ℕ} (hν : 0 < ν) (hρ : 0 ≤ ρ)
    (hgap : (1 : ℝ)/ν ≤ 1-ρ) : ρ^ν ≤ 1/2 := by
  have hνr : 0 < (ν : ℝ) := by exact_mod_cast hν
  let u : ℝ := 1/(ν : ℝ)
  have hu : 0 < u := by dsimp [u]; positivity
  have h₁ : ρ ≤ (1+u)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity : 0 < 1+u)]
    have hx : ρ ≤ 1-u := by dsimp [u]; linarith
    calc
      ρ * (1+u) ≤ (1-u)*(1+u) := mul_le_mul_of_nonneg_right hx (by positivity)
      _ ≤ 1 := by nlinarith [sq_nonneg u]
  have h₂ := one_add_mul_le_pow (a := u) (by linarith) ν
  have hνu : (ν : ℝ)*u = 1 := by dsimp [u]; field_simp
  rw [hνu] at h₂
  calc
    ρ^ν ≤ ((1+u)⁻¹)^ν := pow_le_pow_left₀ hρ h₁ _
    _ = ((1+u)^ν)⁻¹ := inv_pow _ _
    _ ≤ 1/2 := by
      rw [one_div]
      exact (inv_le_inv₀ (by positivity) (by norm_num)).2 (by linarith)

/-- The Cauchy tail majorant is paid by the explicit integer budget. -/
theorem tail_le_half_precision (M ν k : ℕ) (hν : 0 < ν) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hgap : (1 : ℝ)/ν ≤ 1-ρ) :
    (M : ℝ)*ρ^(terms M ν k)/(1-ρ) ≤ (1/2 : ℝ)^k/2 := by
  have hνr : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hgap' : 0 < 1-ρ := (show 0 < (1 : ℝ)/ν by positivity).trans_le hgap
  have hinv : (1-ρ)⁻¹ ≤ (ν : ℝ) := (inv_le_comm₀ hgap' hνr).2 (by simpa [one_div] using hgap)
  let l := (Nat.log 2 (2*M*ν)).succ
  have hpow : ρ^(terms M ν k) ≤ (1/2 : ℝ)^(k+l) := by
    rw [terms,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (pow_block_le_half hν hρ hgap) _
  have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (2*M*ν)
  have hlog' : 2*(M : ℝ)*ν ≤ (2 : ℝ)^l := by
    exact_mod_cast hlog.le
  have hpay : (M : ℝ)*ν*(1/2 : ℝ)^l ≤ 1/2 := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith
  rw [div_eq_mul_inv]
  calc
    _ ≤ (M : ℝ)*(1/2 : ℝ)^(k+l)*(ν : ℝ) := by gcongr
    _ = (1/2 : ℝ)^k*((M : ℝ)*ν*(1/2 : ℝ)^l) := by rw [pow_add]; ring
    _ ≤ _ := by
      rw [div_eq_mul_one_div ((1/2 : ℝ)^k) 2]
      exact mul_le_mul_of_nonneg_left hpay (by positivity)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CauchyDegreeBudget
