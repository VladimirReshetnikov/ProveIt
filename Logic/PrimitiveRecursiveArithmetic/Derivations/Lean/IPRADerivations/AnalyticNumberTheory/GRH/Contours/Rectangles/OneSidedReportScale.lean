import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.OneSidedLeftKernelBudget
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical guards for the original one-sided endpoint

The report fixes the height from the integer cutoff, the rounded square
root and its binary length. The elementary inequalities here convert
those exact choices to the real guards used by the contour analysis.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedReportScale

def reportL (n : ℕ) : ℕ := (Nat.log 2 (2*n)).succ

noncomputable def reportH (y : ℕ) : ℕ := ⌈Real.sqrt (y : ℝ)⌉₊

noncomputable def reportJ (q y : ℕ) : ℕ :=
  reportH y+10+10^6*(q+20)^2*(y+reportH y+1)^3

/-- Every numerical guard apart from the explicit right grid holds at
either of the two designated cutoffs. -/
theorem report_scale_guards (n q y : ℕ) (hn : 100 ≤ n) (hq₀ : 0 < q) (hq : q ≤ n)
    (hy : y = n ∨ y = 2*n) :
    let H := reportH y
    let L := reportL n
    100 ≤ y ∧ 10 ≤ H ∧ 8 ≤ L ∧ y ≤ H^2 ∧
      (H : ℝ) ≤ (11/10)*Real.sqrt y ∧ (y : ℝ) ≤ (2 : ℝ)^L ∧
      Real.log (1600*(q : ℝ)*((H : ℝ)+8)^2) ≤ 3*(L : ℝ) ∧
      Real.log (H : ℝ) ≤ (L : ℝ)/2 ∧ Real.log (y+H : ℕ) ≤ (L : ℝ) := by
  let H := reportH y
  let L := reportL n
  have hy₁ : 100 ≤ y := by rcases hy with rfl | rfl <;> omega
  have hy₂ : y ≤ 2*n := by rcases hy with rfl | rfl <;> omega
  have hyR : (100 : ℝ) ≤ y := by exact_mod_cast hy₁
  have hyR₀ : (0 : ℝ) < y := by linarith
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hqR₀ : (0 : ℝ) < q := by exact_mod_cast hq₀
  have hs10 : (10 : ℝ) ≤ Real.sqrt y := by
    have hs := Real.sqrt_le_sqrt hyR
    rw [show (100 : ℝ) = 10^2 by norm_num, Real.sqrt_sq (by norm_num)] at hs
    exact hs
  have hsY : Real.sqrt (y : ℝ) ≤ Real.sqrt (2*(n : ℝ)) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hy₂)
  have hHlo : Real.sqrt (y : ℝ) ≤ (H : ℝ) := Nat.le_ceil _
  have hHhi : (H : ℝ) < Real.sqrt y+1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hH10 : 10 ≤ H := by exact_mod_cast hs10.trans hHlo
  have hHsmall : (H : ℝ) ≤ (11/10)*Real.sqrt y := by linarith
  have hHsquared : y ≤ H^2 := by
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg (y : ℝ)) hHlo 2
    rw [Real.sq_sqrt hyR₀.le] at hs
    exact_mod_cast hs
  have hL8 : 8 ≤ L := by
    have hd : 2^7 ≤ 2*n := by omega
    have hl := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hd
    unfold L reportL
    omega
  have hL8' : (8 : ℝ) ≤ L := by exact_mod_cast hL8
  have hlog₂ : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9.le]
  have htwoN : 2*n < 2^L := Nat.lt_pow_succ_log_self (by decide) _
  have htwoNR : 2*(n : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast htwoN.le
  have hyPow : (y : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast hy₂.trans htwoN.le
  have hnlog : Real.log (2*(n : ℝ)) ≤ (L : ℝ)*Real.log 2 := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) htwoNR
  have hLpay := mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg (α := ℝ) L)
  have hHs : (H : ℝ)+8 ≤ 2*Real.sqrt (2*(n : ℝ)) := by linarith
  have hHsq := pow_le_pow_left₀ (by positivity : 0 ≤ (H : ℝ)+8) hHs 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hHsq
  have hA : 1600*(q : ℝ)*((H : ℝ)+8)^2 ≤ (2*(n : ℝ))^4 := by
    have hu := mul_le_mul hqR hHsq (sq_nonneg ((H : ℝ)+8)) (Nat.cast_nonneg (α := ℝ) n)
    have hv : (12800 : ℝ) ≤ 16*(n : ℝ)^2 := by nlinarith only [hnR,sq_nonneg ((n : ℝ)-100)]
    have hmul := mul_le_mul_of_nonneg_right hv (sq_nonneg (n : ℝ))
    nlinarith only [hu,hmul]
  have hcharge := Real.log_le_log
    (show 0 < 1600*(q : ℝ)*((H : ℝ)+8)^2 by positivity) hA
  rw [Real.log_pow] at hcharge
  norm_num only [Nat.cast_ofNat] at hcharge
  have hcharge' : Real.log (1600*(q : ℝ)*((H : ℝ)+8)^2) ≤ 3*(L : ℝ) := by
    linarith only [hcharge,hnlog,hLpay,hL8']
  have hHs₁ : (H : ℝ) ≤ (11/10)*Real.sqrt (2*(n : ℝ)) :=
    hHsmall.trans (mul_le_mul_of_nonneg_left hsY (by norm_num))
  have hlogH := Real.log_le_log (show (0 : ℝ) < H by
    exact_mod_cast (show 0 < H by omega)) hHs₁
  rw [Real.log_mul (by norm_num) (Real.sqrt_pos.2 (by positivity)).ne',
    Real.log_sqrt (by positivity)] at hlogH
  have hlogEleven := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 11/10 by norm_num)
  have hlogH' : Real.log (H : ℝ) ≤ (L : ℝ)/2 := by
    linarith only [hlogH,hlogEleven,hnlog,hLpay,hL8']
  have hHY : (H : ℝ) ≤ y := by
    have hsq := Real.sq_sqrt hyR₀.le
    nlinarith only [hHsmall, hs10, hsq, mul_nonneg (by linarith : 0 ≤ Real.sqrt y-10) (Real.sqrt_nonneg (y : ℝ))]
  have hYpow : ((y+H : ℕ) : ℝ) ≤ (2 : ℝ)^(L+1) := by
    push_cast
    rw [pow_succ]
    linarith only [hHY,hyPow]
  have hYlog := Real.log_le_log (show 0 < ((y+H : ℕ) : ℝ) by positivity) hYpow
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_one] at hYlog
  have hYlog' : Real.log (y+H : ℕ) ≤ (L : ℝ) := by
    rw [Nat.cast_add]
    have hpay := mul_le_mul_of_nonneg_left hlog₂
      (show 0 ≤ (L : ℝ)+1 by positivity)
    linarith only [hYlog,hpay,hL8']
  exact ⟨hy₁,hH10,hL8,hHsquared,hHsmall,hyPow,hcharge',hlogH',hYlog'⟩

theorem rpow_three_eighth_le {y : ℝ} (hy : 100 ≤ y) :
    y^(3/8 : ℝ) ≤ (3/5)*Real.sqrt y := by
  have hy₀ : 0 < y := by linarith
  have hroot : (5/3 : ℝ) ≤ y^(1/8 : ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 5/3)
      (Real.rpow_nonneg hy₀.le _) (by norm_num : (0 : ℝ) < 8)).1
    rw [← Real.rpow_mul hy₀.le, show (1/8 : ℝ)*8=1 by norm_num,Real.rpow_one,
      show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    exact (by norm_num : (5/3 : ℝ)^8 ≤ 100).trans hy
  have hprod := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hy₀.le (3/8 : ℝ))
  rw [← Real.rpow_add hy₀,show (1/8 : ℝ)+3/8=1/2 by norm_num,← Real.sqrt_eq_rpow] at hprod
  linarith

/-- Translate both signed-bin charges and the two unit errors to the
numerical input for unsmoothing. -/
theorem assemble_numerical_budget {y L B leftCharge residueCharge : ℝ}
    (hy : 100 ≤ y) (hB : 0 ≤ B) (hBmax : B ≤ 2*(41/4)*L^2)
    (hleft : leftCharge ≤ y^(3/8 : ℝ)*(2800*B))
    (hres : residueCharge ≤ (9/8)*Real.sqrt y*14*B) :
    residueCharge+(leftCharge+2)/(2*Real.pi) ≤ (5740+323)*Real.sqrt y*L^2+2 := by
  have hp : 0 < 2*Real.pi := by positivity
  have hπ : (6 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three.le]
  have hY := rpow_three_eighth_le hy
  have hY' := mul_le_mul_of_nonneg_right hY (show 0 ≤ 2800*B by positivity)
  have hw : (3/5)*Real.sqrt y*(2800*B) ≤ (3/5)*Real.sqrt y*(2800*(2*(41/4)*L^2)) := by
    gcongr
  have hleft' : leftCharge/(2*Real.pi) ≤ 5740*Real.sqrt y*L^2 := by
    apply (div_le_iff₀ hp).2
    have hP := mul_le_mul_of_nonneg_left hπ
      (show 0 ≤ 5740*Real.sqrt y*L^2 by positivity)
    nlinarith only [hleft,hY',hw,hP]
  have hres' : residueCharge ≤ 323*Real.sqrt y*L^2 := by
    have hR := mul_le_mul_of_nonneg_left hBmax
      (show 0 ≤ (9/8 : ℝ)*Real.sqrt y*14 by positivity)
    have hpos : 0 ≤ Real.sqrt y*L^2 := by positivity
    nlinarith only [hres,hR,hpos]
  have htwo : (2 : ℝ)/(2*Real.pi) ≤ 2 := (div_le_iff₀ hp).2 (by linarith only [hπ])
  rw [add_div]
  linarith only [hleft',hres',htwo]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedReportScale
