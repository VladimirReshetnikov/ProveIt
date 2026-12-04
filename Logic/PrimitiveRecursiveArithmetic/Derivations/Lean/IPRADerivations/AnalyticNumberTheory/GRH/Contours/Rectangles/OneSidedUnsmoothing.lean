import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedPrimeAverage

/-!
# Unsmoothing the finite prime-power average

The change in the count on the smoothing interval is bounded by the
number of new integer indices times the logarithm of the upper cutoff.
This gives the report's unsmoothing error without a limiting step.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedUnsmoothing

open ArithmeticFunction Complex MeasureTheory Set
open OneSidedPrimeAverage (finitePrimePowerStep)
open scoped Interval BigOperators

theorem finitePrimePowerStep_cutoff {q : ℕ} (χ : DirichletCharacter ℂ q) {y Y : ℕ}
    (hyY : y ≤ Y) :
    finitePrimePowerStep χ Y (y : ℝ) = ∑ n ∈ Finset.range (y+1), χ n*((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
  simp only [finitePrimePowerStep, Set.indicator]
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, mem_Ici, Nat.cast_le]
  omega

private theorem intervalIntegrable_primePowerStep {q : ℕ} (χ : DirichletCharacter ℂ q)
    (Y : ℕ) (a b : ℝ) : IntervalIntegrable (finitePrimePowerStep χ Y) volume a b := by
  let f := fun n : ℕ => (Ici (n : ℝ)).indicator
    (fun _ => χ n*((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
  have hf (n : ℕ) : IntervalIntegrable (f n) volume a b :=
    intervalIntegrable_iff.2
      ((intervalIntegrable_const (μ := volume)).def'.indicator measurableSet_Ici)
  have hEq : finitePrimePowerStep χ Y = ∑ n ∈ Finset.range (Y+1), f n := by
    funext v
    simp only [finitePrimePowerStep, Finset.sum_apply, f]
  rw [hEq]
  exact IntervalIntegrable.sum (Finset.range (Y+1)) (fun n _ => hf n)

theorem norm_primePowerStep_sub_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (y H : ℕ) {v : ℝ} (hv : v ∈ Icc (y : ℝ) ((y+H : ℕ) : ℝ)) :
    ‖finitePrimePowerStep χ (y+H) v-finitePrimePowerStep χ (y+H) y‖ ≤
      (H : ℝ)*Real.log (y+H : ℕ) := by
  classical
  let a := fun n : ℕ => χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  let S := (Finset.range (y+H+1)).filter (fun n => y<n)
  have hsub : finitePrimePowerStep χ (y+H) v-finitePrimePowerStep χ (y+H) y =
      ∑ n ∈ S, (Ici (n : ℝ)).indicator (fun _ => a n) v := by
    unfold finitePrimePowerStep S
    rw [← Finset.sum_sub_distrib,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : y < n
    · have hb : (y : ℝ) ∉ Ici (n : ℝ) := not_le_of_gt (show (y : ℝ) < n by exact_mod_cast hn)
      simp only [if_pos hn,Set.indicator_of_notMem hb,sub_zero,a]
    · have hny : (n : ℝ) ≤ y := by exact_mod_cast le_of_not_gt hn
      have hb : (y : ℝ) ∈ Ici (n : ℝ) := hny
      have hnv : v ∈ Ici (n : ℝ) := hny.trans hv.1
      simp only [if_neg hn,Set.indicator_of_mem hb,Set.indicator_of_mem hnv,sub_self]
  have hS : S = Finset.Ioc y (y+H) := by
    ext n
    simp [S,Finset.mem_Ioc,and_comm]
  rw [hsub]
  refine (norm_sum_le _ _).trans ?_
  have hY : 0 ≤ Real.log ((y+H : ℕ) : ℝ) := Real.log_natCast_nonneg _
  calc
    _ ≤ ∑ _ ∈ S, Real.log ((y+H : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_Ioc.1 (hS ▸ hn)
      have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hn'.1
      have hnY : (n : ℝ) ≤ ((y+H : ℕ) : ℝ) := by exact_mod_cast hn'.2
      by_cases h : v ∈ Ici (n : ℝ)
      · rw [Set.indicator_of_mem h]
        change ‖χ n*((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤ _
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ((mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
          ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log hn₀ hnY)
      · rwa [Set.indicator_of_notMem h,norm_zero]
    _ = _ := by simp [hS,Nat.card_Ioc]

/-- The report's explicit cost of removing the average. -/
theorem unsmoothing_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (y H : ℕ) (hH : 0 < H) :
    ‖(∫ v : ℝ in (y : ℝ)..((y+H : ℕ) : ℝ), finitePrimePowerStep χ (y+H) v)/(H : ℂ)-
        (∑ n ∈ Finset.range (y+1), χ n*((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))‖ ≤
      (H : ℝ)*Real.log (y+H : ℕ) := by
  let Y := y+H
  let A := finitePrimePowerStep χ Y (y : ℝ)
  have hyY : y ≤ Y := Nat.le_add_right _ _
  have hh : (0 : ℝ) < H := Nat.cast_pos.2 hH
  have hh' : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hH.ne'
  have hlen : ((Y : ℕ) : ℝ)-(y : ℝ) = H := by
    unfold Y
    push_cast
    ring
  have hI :
      (∫ v : ℝ in (y : ℝ)..(Y : ℝ), (finitePrimePowerStep χ Y v-A)) =
        (∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep χ Y v)-(H : ℂ)*A := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_primePowerStep χ Y y Y)
      intervalIntegrable_const, intervalIntegral.integral_const, hlen, Complex.real_smul, Complex.ofReal_natCast]
  have hEq :
      (∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep χ Y v)/(H : ℂ)-A =
        (∫ v : ℝ in (y : ℝ)..(Y : ℝ), (finitePrimePowerStep χ Y v-A))/(H : ℂ) := by
    rw [hI,sub_div,_root_.mul_comm (H : ℂ) A,mul_div_cancel_right₀ _ hh']
  rw [← finitePrimePowerStep_cutoff χ hyY, hEq, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hh).2
  have hb : ‖∫ v : ℝ in (y : ℝ)..(Y : ℝ), (finitePrimePowerStep χ Y v-A)‖ ≤
      ((H : ℝ)*Real.log (Y : ℕ))*|((Y : ℕ) : ℝ)-(y : ℝ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    rw [uIoc_of_le (by exact_mod_cast hyY)] at hv
    exact norm_primePowerStep_sub_le χ y H ⟨hv.1.le,hv.2⟩
  rw [hlen,abs_of_pos hh] at hb
  exact hb

/-- Numerical closure of the quartic nonprincipal budget after both
contour charges and both unit errors have been paid. -/
theorem unsmoothing_6500 {q : ℕ} (χ : DirichletCharacter ℂ q) (y H L : ℕ)
    (hy : 100 ≤ y) (hH : 0 < H) (hL : 8 ≤ L)
    (hsmall : (H : ℝ) ≤ (11/10)*Real.sqrt y)
    (hlog : Real.log (y+H : ℕ) ≤ L)
    (haverage :
      ‖(∫ v : ℝ in (y : ℝ)..((y+H : ℕ) : ℝ), finitePrimePowerStep χ (y+H) v)/(H : ℂ)‖ ≤
        (5740+323)*Real.sqrt y*(L : ℝ)^2+2) :
    ‖∑ n ∈ Finset.range (y+1), χ n*((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      6500*Real.sqrt y*(L : ℝ)^2 := by
  let A := (∫ v : ℝ in (y : ℝ)..((y+H : ℕ) : ℝ), finitePrimePowerStep χ (y+H) v)/(H : ℂ)
  let ψ := ∑ n ∈ Finset.range (y+1), χ n*((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  have hΔ : ‖A-ψ‖ ≤ (H : ℝ)*Real.log (y+H : ℕ) := unsmoothing_bound χ y H hH
  have hψ : ‖ψ‖ ≤ ‖A‖+‖A-ψ‖ := by
    calc
      _ ≤ ‖ψ-A‖+‖A‖ := norm_le_norm_sub_add ψ A
      _ = _ := by rw [norm_sub_rev ψ A,_root_.add_comm]
  have hSL : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have hy' : (100 : ℝ) ≤ y := by exact_mod_cast hy
  have hS : (10 : ℝ) ≤ Real.sqrt y := by
    have hs := Real.sqrt_le_sqrt hy'
    rw [show (100 : ℝ) = 10^2 by norm_num, Real.sqrt_sq (by norm_num)] at hs
    exact hs
  have hg : (H : ℝ)*Real.log (y+H : ℕ) ≤ (11/10)*Real.sqrt y*(L : ℝ) :=
    mul_le_mul hsmall hlog (Real.log_natCast_nonneg _) (by positivity)
  have hmult : (11/10 : ℝ)*Real.sqrt y*(L : ℝ) ≤
      Real.sqrt y*(L : ℝ)^2 :=
    have hpow : (11/10 : ℝ)*(L : ℝ) ≤ (L : ℝ)^2 := by
      nlinarith only [hSL,mul_nonneg (sub_nonneg.mpr hSL) (Nat.cast_nonneg (α := ℝ) L)]
    calc
      _ = Real.sqrt y*((11/10 : ℝ)*(L : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
  have htwo : (2 : ℝ) ≤ Real.sqrt y*(L : ℝ)^2 := by
    have hp : (64 : ℝ) ≤ (L : ℝ)^2 := by nlinarith only [hSL]
    nlinarith only [mul_le_mul hS hp (by norm_num : (0 : ℝ) ≤ 64) (Real.sqrt_nonneg (y : ℝ))]
  change ‖A‖ ≤ _ at haverage
  linarith only [haverage,hΔ,hψ,hg,hmult,htwo,
    show 0 ≤ Real.sqrt y*(L : ℝ)^2 from by positivity]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedUnsmoothing
