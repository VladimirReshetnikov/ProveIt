import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootNativeBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedWeightBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftWeightedScoreReading

/-! The native numerical theorem verifies the object harmonic charge in the standard model. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootNativeBudgetReading

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open OneSidedReportScale (reportL reportH report_scale_guards)
open OneSidedReportScaleTerms (reportLT reportHT read_reportLT read_reportHT)
open OneSidedWeightBudget (charge weighted_bins_le)
open QuarticTaylorContour (weight)
open RetainedCrossedRootNativeBudget (harmonicBudget)
open RetainedLeftBinWeights (weightNumerator weightDenominator weight_denominator_positive read_weight)
open RetainedLeftCommonCharge (chargeDenominator chargeNumerator chargeBody charge_body_at read_common_charge)
open RetainedLeftWeightedScore (weightedChargeMass weighted_charge_at)
open StandardArithmetic (holds_le eval_mul eval_succ)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators

variable {n : ℕ}

private theorem min_log (q j : ℕ) (hq : 0 < q) : (11 : ℝ) ≤ charge q j := by
  let A := 1600*(q : ℝ)*((j : ℝ)+8)^2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hj : (8 : ℝ) ≤ (j : ℝ)+8 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hj' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hj 2
  have hA : (102400 : ℝ) ≤ A := by
    have h := mul_le_mul hq1 hj' (by positivity) (by positivity)
    dsimp only [A]
    norm_num at h
    linarith
  have ex : Real.exp 11 ≤ 102400 := by
    calc
      _ = (Real.exp 1)^11 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (11/4 : ℝ)^11 := pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_one_lt_d9.le.trans (by norm_num)) 11
      _ ≤ _ := by norm_num
  exact (Real.le_log_iff_exp_le (show 0 < A from _root_.lt_of_lt_of_le (by norm_num) hA)).2 (ex.trans hA)

private theorem read_charge_mass (q J H : PTm n) (e : Fin n → ℕ) :
    let W := (termValue (weightDenominator J) e : ℝ)
    (termValue (weightedChargeMass chargeBody J H q) e : ℝ)/(16*W) =
      ∑ j ∈ Finset.range (termValue J e+1), weight (termValue H e) j*(termValue (chargeNumerator q (num j)) e : ℝ)/16 := by
  intro W
  have rows : termValue (weightedChargeMass chargeBody J H q) e =
      ∑ j ∈ Finset.range (termValue J e+1),
        termValue (weightNumerator J H (num j)) e*termValue (chargeNumerator q (num j)) e := by
    rw [weightedChargeMass, RetainedLeftMaskedBinReading.read_sumF_cells, eval_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [StandardArithmetic.eval_eq e (weighted_charge_at chargeBody J H q (num j)), eval_mul,
      StandardArithmetic.eval_eq e (charge_body_at q (num j))]
  rw [rows]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have read := read_weight J H (num j) e (by simpa only [eval_numeral] using Nat.le_of_lt_succ (Finset.mem_range.1 hj))
  rw [eval_numeral] at read
  rw [← read]
  dsimp only [W]
  ring

/-- The original weighted scalar theorem verifies the tighter additive charge budget on every standard report. -/
theorem harmonic_budget_standard_holds (q J n₀ y : PTm n) (e : Fin n → ℕ)
    (hn : 100 ≤ termValue n₀ e) (hq : 0 < termValue q e) (hqBound : termValue q e ≤ termValue n₀ e)
    (hy : termValue y e = termValue n₀ e ∨ termValue y e = 2*termValue n₀ e) :
    naturalTerms.Holds (harmonicBudget q J (reportHT y) (reportLT n₀)) e := by
  let H := reportH (termValue y e)
  let T := reportL (termValue n₀ e)
  let h := reportHT y
  let ell := reportLT n₀
  let W := (termValue (weightDenominator J) e : ℝ)
  let M := (termValue (weightedChargeMass chargeBody J h q) e : ℝ)
  have clocks := report_scale_guards (termValue n₀ e) (termValue q e) (termValue y e) hn hq hqBound hy
  have hW : 0 < W := Nat.cast_pos.mpr ((holds_le one (weightDenominator J) e).1
      (naturalTerms_sound (weight_denominator_positive (Γ := []) J) e (by simp)))
  have native := weighted_bins_le H (termValue J e) (termValue q e) T hq clocks.2.1
    (by exact_mod_cast clocks.2.2.1) clocks.2.2.2.2.2.2.1 clocks.2.2.2.2.2.2.2.1
  have hterms : M/(16*W) ≤ (89/88)*(∑ j ∈ Finset.range (termValue J e+1), weight H j*charge (termValue q e) j) := by
    rw [show M/(16*W) = _ from read_charge_mass q J h e, read_reportHT, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have lower := min_log (termValue q e) j hq
    have enc := (read_common_charge q (num j) e hq).2.1
    have enc' : (termValue (chargeNumerator q (num j)) e : ℝ)/16 ≤ charge (termValue q e) j+1/8 := by
      simpa only [charge, eval_numeral] using enc
    have w : 0 ≤ weight H j := by unfold weight; split <;> positivity
    have calcLe : (termValue (chargeNumerator q (num j)) e : ℝ)/16 ≤ (89/88)*charge (termValue q e) j := by
      linarith
    exact (show weight H j*(termValue (chargeNumerator q (num j)) e : ℝ)/16 ≤ _ from
      (by rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left calcLe w).trans_eq (by ring)))
  have numerical : 352*M ≤ 3649*(16*W)*((T : ℝ)*T) := by
    have paid := hterms.trans (mul_le_mul_of_nonneg_left native (by norm_num))
    have clear := (div_le_iff₀ (by positivity : 0 < 16*W)).1 paid
    nlinarith only [clear]
  rw [harmonicBudget, holds_le]
  simp only [chargeDenominator, eval_numeral, eval_mul, read_reportLT]
  dsimp only [M,W,T,h] at numerical
  exact_mod_cast numerical

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootNativeBudgetReading
