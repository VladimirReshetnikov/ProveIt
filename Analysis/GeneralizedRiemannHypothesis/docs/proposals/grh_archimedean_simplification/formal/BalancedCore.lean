import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith

/-!
# Balanced sets and the shell-area shortcut

Component validation for the proposed simplification of RealPlaceGauge and
RealShells.  This file does not import the GRH project and does not implement
the application-specific stableProducts balance or matrix-size argument.

Validated against Lean 4.35.0 and mathlib revision
56a005855ea17e0b0958f73ec801ae140b0a1679.
-/

namespace GRHSimplification

open MeasureTheory

/-- A complex balanced set omitting a nonzero point lies in the open disk
whose radius is the modulus of that point. No measurability or closedness
assumption is needed. -/
theorem balanced_subset_ball {S : Set ℂ}
    (hbal : ∀ a z : ℂ, ‖a‖ ≤ 1 → z ∈ S → a * z ∈ S)
    {c : ℂ} (hc : c ≠ 0) (hcS : c ∉ S) :
    S ⊆ Metric.ball 0 ‖c‖ := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right]
  by_contra! hnorm
  have hzpos : 0 < ‖z‖ := (norm_pos_iff.mpr hc).trans_le hnorm
  have hratio : ‖c / z‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one hzpos).mpr hnorm
  have hmem : (c / z) * z ∈ S := hbal (c / z) z hratio hz
  exact hcS (by simpa [div_mul_cancel₀ c (norm_pos_iff.mp hzpos)] using hmem)

/-- Lebesgue outer measure has the same disk upper bound. In particular,
the lemma does not assume that the balanced set is measurable. -/
theorem volume_balanced_le {S : Set ℂ}
    (hbal : ∀ a z : ℂ, ‖a‖ ≤ 1 → z ∈ S → a * z ∈ S)
    {c : ℂ} (hc : c ≠ 0) (hcS : c ∉ S) :
    volume S ≤ ENNReal.ofReal (Real.pi * ‖c‖ ^ 2) := by
  calc
    volume S ≤ volume (Metric.ball 0 ‖c‖) :=
      measure_mono (balanced_subset_ball hbal hc hcS)
    _ = ENNReal.ofReal (Real.pi * ‖c‖ ^ 2) := by
      rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_nonneg,
        ENNReal.ofReal_pow (norm_nonneg _), ← NNReal.coe_real_pi,
        ENNReal.ofReal_coe_nnreal, mul_comm]

/-- The scalar estimate underlying the shell argument. The application
takes `A = Real.pi`, using `Real.pi_le_four`. -/
theorem quadratic_shell_budget {A T τ : ℝ} (hA : A ≤ 4)
    (hT : 0 < T) (hτ : T⁻¹ ≤ τ / 2) :
    A * (T⁻¹) ^ 2 ≤ τ ^ 2 := by
  have h_inv_pos : 0 < T⁻¹ := inv_pos.mpr hT
  have hτpos : 0 < τ := by linarith
  have hfactor : 0 ≤ (τ - 2 * T⁻¹) * (τ + 2 * T⁻¹) :=
    mul_nonneg (by linarith) (by linarith)
  calc
    A * (T⁻¹) ^ 2 ≤ 4 * (T⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_right hA (sq_nonneg _)
    _ ≤ τ ^ 2 := by nlinarith

/-- The exact scalar disk-area budget used in RealShells. -/
theorem pi_inv_sq_le {T τ : ℝ} (hT : 0 < T) (hτ : T⁻¹ ≤ τ / 2) :
    Real.pi * (T⁻¹) ^ 2 ≤ τ ^ 2 :=
  quadratic_shell_budget Real.pi_le_four hT hτ

/-- The inverse-area endpoint needed by the shell argument. Extended
nonnegative inversion covers zero area automatically. -/
theorem inverse_area_shell {S : Set ℂ}
    (hbal : ∀ a z : ℂ, ‖a‖ ≤ 1 → z ∈ S → a * z ∈ S)
    {T τ : ℝ} (hT : 0 < T) (hτ : T⁻¹ ≤ τ / 2)
    (hcS : ((T⁻¹ : ℝ) : ℂ) ∉ S) :
    (ENNReal.ofReal τ ^ 2)⁻¹ ≤ (volume S)⁻¹ := by
  have h_inv_pos : 0 < T⁻¹ := inv_pos.mpr hT
  have hc : ((T⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h_inv_pos.ne'
  have hτnonneg : 0 ≤ τ := by linarith
  have hnorm : ‖((T⁻¹ : ℝ) : ℂ)‖ = T⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_inv_pos]
  apply ENNReal.inv_le_inv.mpr
  calc
    volume S ≤ ENNReal.ofReal (Real.pi * (T⁻¹) ^ 2) := by
      simpa only [hnorm] using volume_balanced_le hbal hc hcS
    _ ≤ ENNReal.ofReal (τ ^ 2) := ENNReal.ofReal_le_ofReal (pi_inv_sq_le hT hτ)
    _ = ENNReal.ofReal τ ^ 2 := ENNReal.ofReal_pow hτnonneg 2

/-- The existing `IsCommonBound` exponent has at least 45 units of slack.
Equivalently, its gap is `(192*n-2)*(j+1)-145 >= 45`. -/
theorem gaussian_budget_exponent (n j : ℕ) (hn : 1 ≤ n) :
    145 + (2 * j + 2) * (3 * n + 1) + 45 ≤ 2 * (99 * n * (j + 1)) := by
  have hjn : j ≤ n * j := by simpa using Nat.mul_le_mul_right j hn
  nlinarith

/-- The proposed Gaussian moment bound fits the unchanged numerical budget.
This is a scalar inequality, separate from the unformalized integral theorem.
Here `D` is the ambient complex dimension and `D-s = 3n+1`.
-/
theorem gaussian_moment_budget {L : ℝ} {D s n j : ℕ}
    (hL : 4 ≤ L) (hn : 1 ≤ n) (hD : D = s + 3 * n + 1)
    (hDL : (D : ℝ) ≤ L) :
    Real.exp 1 * Real.pi ^ D * 36 ^ s / (s.factorial : ℝ) *
        ((D : ℝ) * (L ^ j) ^ 2) ^ (D - s) ≤
      (L ^ 2) ^ (99 * n * (j + 1)) := by
  have hLpos : 0 < L := by linarith
  have hD' : D = s + (3 * n + 1) := by omega
  have hgap : D - s = 3 * n + 1 := by omega
  have hseries : (36 * Real.pi) ^ s / (s.factorial : ℝ) ≤ Real.exp (36 * Real.pi) :=
    Real.pow_div_factorial_le_exp (36 * Real.pi) (by positivity) s
  have hexp_one : Real.exp 1 ≤ L := Real.exp_one_lt_three.le.trans (by linarith)
  have hconst : Real.exp (1 + 36 * Real.pi) ≤ L ^ 145 := by
    calc
      Real.exp (1 + 36 * Real.pi) ≤ Real.exp 145 :=
        Real.exp_le_exp.mpr (by linarith [Real.pi_le_four])
      _ = Real.exp 1 ^ 145 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ L ^ 145 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_one _
  calc
    _ = Real.exp 1 * ((36 * Real.pi) ^ s / (s.factorial : ℝ)) *
        Real.pi ^ (3 * n + 1) * ((D : ℝ) * (L ^ j) ^ 2) ^ (3 * n + 1) := by
      rw [hgap, hD', pow_add, mul_pow]
      ring
    _ ≤ Real.exp 1 * Real.exp (36 * Real.pi) *
        L ^ (3 * n + 1) * (L * (L ^ j) ^ 2) ^ (3 * n + 1) := by
      gcongr
      exact Real.pi_le_four.trans hL
    _ = Real.exp (1 + 36 * Real.pi) * L ^ ((2 * j + 2) * (3 * n + 1)) := by
      rw [← Real.exp_add]
      ring
    _ ≤ L ^ 145 * L ^ ((2 * j + 2) * (3 * n + 1)) := by
      gcongr
    _ = L ^ (145 + (2 * j + 2) * (3 * n + 1)) := (pow_add ..).symm
    _ ≤ L ^ (2 * (99 * n * (j + 1))) :=
      pow_le_pow_right₀ (by linarith) (by have := gaussian_budget_exponent n j hn; omega)
    _ = (L ^ 2) ^ (99 * n * (j + 1)) := pow_mul ..

end GRHSimplification

#print axioms GRHSimplification.balanced_subset_ball
#print axioms GRHSimplification.volume_balanced_le
#print axioms GRHSimplification.quadratic_shell_budget
#print axioms GRHSimplification.pi_inv_sq_le
#print axioms GRHSimplification.inverse_area_shell
#print axioms GRHSimplification.gaussian_budget_exponent
#print axioms GRHSimplification.gaussian_moment_budget
