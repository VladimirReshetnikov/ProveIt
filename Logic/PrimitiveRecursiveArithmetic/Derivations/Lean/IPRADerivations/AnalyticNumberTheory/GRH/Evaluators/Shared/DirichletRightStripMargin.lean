import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Uniform Dirichlet margins to the right of one

The inverse Dirichlet series has coefficients of norm at most one.
The real integral test bounds that series uniformly at every height.
The same argument bounds the regularized principal factor after
including the modulus of the factor removing its pole.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DirichletRightStripMargin

open DirichletCharacter Set MeasureTheory
open scoped ArithmeticFunction.Moebius LSeries.notation

private theorem tsum_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hneg : -σ < -1 := by linarith only [hσ]
  have hσ₀ : 0 < σ := zero_lt_one.trans hσ
  have hσne : -σ ≠ 0 := neg_ne_zero.mpr hσ₀.ne'
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.2 hneg
  have htail : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
    hs.comp_injective Nat.succ_injective
  have hone : (0 : ℝ) < ((1 : ℕ) : ℝ) := Nat.cast_pos.2 Nat.one_pos
  have hant : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Ici ((1 : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hone.trans_le hx) hxy (neg_nonpos.2 hσ₀.le)
  have htailBound := hant.tsum_comp_add_le_integral 1
    (integrableOn_Ioi_rpow_of_lt hneg hone)
    (fun _ hx => Real.rpow_nonneg (hone.trans (mem_Ioi.1 hx)).le _)
  have hI : (∫ x : ℝ in Ioi 1, x ^ (-σ)) = 1 / (σ - 1) := by
    rw [integral_Ioi_rpow_of_lt hneg zero_lt_one, Real.one_rpow, neg_div, show -σ + 1 = -(σ - 1) by ring,
      div_neg, neg_neg]
  have htail' : (∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-σ)) ≤ 1 / (σ - 1) := by
    simpa only [Nat.cast_one, hI] using htailBound
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow hσne, zero_add,
    htail.tsum_eq_zero_add, Nat.zero_add, Nat.cast_one, Real.one_rpow]
  exact add_le_add (le_refl (1 : ℝ)) htail'

/-- The absolute inverse Dirichlet series is bounded by the integral majorant. -/
theorem norm_reciprocal_series_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) {z : ℂ} (hz : σ ≤ z.re) :
    ‖LSeries (↗χ * ↗μ) z‖ ≤ 1 + 1 / (σ - 1) := by
  let g := (↗χ * ↗μ : ℕ → ℂ)
  have hσ₀ : 0 < σ := zero_lt_one.trans hσ
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.2 (by linarith only [hσ])
  have ht (n : ℕ) : ‖LSeries.term g z n‖ ≤ (n : ℝ) ^ (-σ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.term_zero, norm_zero, Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr hσ₀.ne')]
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    have hg : ‖g n‖ ≤ 1 := by
      change ‖χ n * (μ n : ℂ)‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_mul (χ.norm_le_one n) hμ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [LSeries.norm_term_eq, if_neg hn]
    refine (div_le_div_of_nonneg_right hg (Real.rpow_pos_of_pos hn₀ _).le).trans ?_
    rw [one_div, ← Real.rpow_neg hn₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg hz)
  have hnorm : Summable (fun n => ‖LSeries.term g z n‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) ht
  exact (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum ht hs).trans (tsum_rpow_neg_le hσ))

/-- The resulting lower margin includes principal and imprimitive
characters and is uniform in the ordinate and modulus. -/
theorem lower_norm_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) {z : ℂ} (hz : σ ≤ z.re) :
    (σ - 1) / σ ≤ ‖χ.LFunction z‖ := by
  have hσ₀ : 0 < σ - 1 := sub_pos.2 hσ
  have hσ₁ : 0 < σ := zero_lt_one.trans hσ
  have hmul := congrArg norm (DirichletCharacter.LSeries.mul_mu_eq_one χ (hσ.trans_le hz))
  rw [norm_mul, norm_one, ← χ.LFunction_eq_LSeries (hσ.trans_le hz)] at hmul
  have hp := (hmul.ge.trans
    (mul_le_mul_of_nonneg_left (norm_reciprocal_series_le χ hσ hz) (norm_nonneg (χ.LFunction z))))
  have hval : (1 + 1 / (σ - 1) : ℝ) = σ / (σ - 1) := by
    field_simp
    ring
  rw [hval, ← mul_div_assoc] at hp
  have he := (le_div_iff₀ hσ₀).1 hp
  exact (div_le_iff₀ hσ₁).2 (by simpa only [one_mul, mul_comm] using he)

/-- The exact factor regularizing the principal character adds a further
factor of at least the real distance from one. -/
theorem lower_norm_regularized_principal (q : ℕ) [NeZero q]
    {σ : ℝ} (hσ : 1 < σ) {z : ℂ} (hz : σ ≤ z.re) :
    (σ - 1) * ((σ - 1) / σ) ≤ ‖LFunctionTrivChar₁ q z‖ := by
  have hσ₀ : 0 < σ - 1 := sub_pos.2 hσ
  have hσ₁ : 0 < σ := zero_lt_one.trans hσ
  have hz' : z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hz
    exact hσ.not_ge hz
  have hdist : σ - 1 ≤ ‖z - 1‖ := by
    have hre : (z - 1).re = z.re - 1 := by simp
    refine (sub_le_sub_right hz 1).trans ?_
    have h := Complex.abs_re_le_norm (z - 1)
    rwa [hre, abs_of_nonneg (sub_nonneg.2 (hσ.le.trans hz))] at h
  rw [LFunctionTrivChar₁, Function.update_of_ne hz', norm_mul]
  exact mul_le_mul hdist (lower_norm_LFunction (1 : DirichletCharacter ℂ q) hσ hz)
    (div_nonneg hσ₀.le hσ₁.le) (norm_nonneg _)

theorem one_third_le_norm_LFunction_of_three_halves_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    (1 / 3 : ℝ) ≤ ‖χ.LFunction z‖ := by
  have h := lower_norm_LFunction χ (by norm_num : (1 : ℝ) < 3 / 2) hz
  norm_num at h ⊢
  exact h

theorem one_sixth_le_norm_regularized_principal_of_three_halves_le (q : ℕ) [NeZero q]
    {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    (1 / 6 : ℝ) ≤ ‖LFunctionTrivChar₁ q z‖ := by
  have h := lower_norm_regularized_principal q (by norm_num : (1 : ℝ) < 3 / 2) hz
  norm_num at h ⊢
  exact h

theorem half_le_norm_LFunction_of_two_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 2 ≤ z.re) :
    (1 / 2 : ℝ) ≤ ‖χ.LFunction z‖ := by
  have h := lower_norm_LFunction χ (by norm_num : (1 : ℝ) < 2) hz
  norm_num at h ⊢
  exact h

theorem half_le_norm_regularized_principal_of_two_le (q : ℕ) [NeZero q]
    {z : ℂ} (hz : 2 ≤ z.re) :
    (1 / 2 : ℝ) ≤ ‖LFunctionTrivChar₁ q z‖ := by
  have h := lower_norm_regularized_principal q (by norm_num : (1 : ℝ) < 2) hz
  norm_num at h ⊢
  exact h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DirichletRightStripMargin
