import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.OneSidedHorizontalContour
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Kernel and error budget for the one-sided horizontal edges
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalError

open MeasureTheory Set OneSidedSplitPolynomial OneSidedLocalMajorant
open scoped Interval

/-- Smoothing kernel for averaging the prime-power count from (y) to (Y). -/
noncomputable def smoothingKernel (y Y h : ℝ) (z : ℂ) : ℂ :=
  (((Y : ℂ)^(z+1))-((y : ℂ)^(z+1)))/((h : ℂ)*z*(z+1))

/-- The report's kernel bound applies to either horizontal edge and
also to every point of the right line beyond the chosen height. -/
theorem norm_smoothingKernel_le {y Y h J : ℝ} (hy : 1 ≤ y) (hyY : y ≤ Y)
    (hh : 0 < h) (hJ : 0 < J) {z : ℂ}
    (hzHigh : z.re ≤ 2) (hzIm : J ≤ |z.im|) :
    ‖smoothingKernel y Y h z‖ ≤ 2*Y^3/(h*J^2) := by
  have hy0 : 0 < y := by linarith
  have hY1 : 1 ≤ Y := hy.trans hyY
  have hY0 : 0 < Y := by linarith
  have hre (a : ℝ) (ha : 1 ≤ a) (haY : a ≤ Y) : a^(z+1).re ≤ Y^3 := by
    have h1 : (z+1).re ≤ 3 := by rw [Complex.add_re,Complex.one_re]; linarith
    have h2 : a^(3 : ℝ) ≤ Y^(3 : ℝ) :=
      Real.rpow_le_rpow (by linarith) haY (by norm_num)
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast] at h2
    exact (Real.rpow_le_rpow_of_exponent_le ha h1).trans (by simpa using h2)
  have hnum :
      ‖(Y : ℂ)^(z+1)-(y : ℂ)^(z+1)‖ ≤ 2*Y^3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0,Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    linarith [hre Y hY1 le_rfl,hre y hy hyY]
  have hz0 : J ≤ ‖z‖ := hzIm.trans (Complex.abs_im_le_norm z)
  have hz1 : J ≤ ‖z+1‖ := hzIm.trans (by simpa using Complex.abs_im_le_norm (z+1))
  have hden : h*J^2 ≤ h*‖z‖*‖z+1‖ := by
    rw [_root_.mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hz0 hz1 hJ.le (norm_nonneg _)) hh.le
  rw [smoothingKernel,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)

/-- Coarse logarithmic majorant used to pay for the horizontal displacement
and for the tails with the same report height. -/
theorem report_charge_le_sqrt {q J : ℝ} (hq : 1 ≤ q) (hJ : 1 ≤ J) :
    Real.log (1600*q*(J+8)^2) ≤ (q+20)*Real.sqrt J := by
  have hq0 : 0 < q := by linarith
  have hJ0 : 0 < J := by linarith
  have hlog2 := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
  have hlarge : Real.log 1600 ≤ 11 := by
    have h := Real.log_le_log (show 0 < (1600 : ℝ) by norm_num)
      (show (1600 : ℝ) ≤ (2 : ℝ)^11 by norm_num)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have h16 : Real.log 16 ≤ 4 := by
    rw [show (16 : ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
    linarith
  have hJ8 := Real.log_le_log (show 0 < J+8 by linarith)
    (show J+8 ≤ 16*J by linarith)
  rw [Real.log_mul (by norm_num) hJ0.ne'] at hJ8
  have hs : 1 ≤ Real.sqrt J := Real.one_le_sqrt.2 hJ
  have hJs : Real.log J = 2*Real.log (Real.sqrt J) := by
    conv_lhs => rw [← Real.sq_sqrt hJ0.le,Real.log_pow]
    norm_num
  have hlogJ : Real.log J ≤ 2*(Real.sqrt J-1) := by
    rw [hJs]
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hJ0)]
  have hlogq := Real.log_le_sub_one_of_pos hq0
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hq0.ne',Real.log_pow]
  push_cast
  nlinarith only [hlarge,h16,hJ8,hs,hlogJ,hlogq,mul_nonneg
    (show 0 ≤ q+16 by linarith) (show 0 ≤ Real.sqrt J-1 by linarith)]

/-- The height in the report pays for both full-width horizontal norms,
even after reserving the sum of the two Euler-line scalar tail bounds. -/
theorem horizontal_error_budget {q J Y h : ℝ} (hq : 1 ≤ q) (hJ : 1 ≤ J)
    (hY : 1 ≤ Y) (hh : 1 ≤ h)
    (hheight : 10^6*(q+20)^2*(Y+1)^3 ≤ J) :
    (2*Y^3/(h*J^2)) * (7200*Real.log (1600*q*(J+8)^2))
      + 8*Y^3/(h*J) < 1 := by
  have hJ0 : 0 < J := by linarith
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := by linarith
  have hq0 : 0 < q+20 := by linarith
  have hs : Real.sqrt J ≤ J := Real.sqrt_le_self_iff.2 (Or.inr hJ)
  have hd := (report_charge_le_sqrt hq hJ).trans (mul_le_mul_of_nonneg_left hs hq0.le)
  have hmain := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 7200))
    (show 0 ≤ 2*Y^3/(h*J^2) by positivity)
  have hcancel : (2*Y^3/(h*J^2))*(7200*((q+20)*J)) =
      14400*(q+20)*Y^3/(h*J) := by
    field_simp
    ring
  rw [hcancel] at hmain
  refine (add_le_add hmain le_rfl).trans_lt ?_
  rw [← add_div]
  apply (div_lt_iff₀ (by positivity)).2
  have hqCharge : 14400*(q+20)+8 < 10^6*(q+20)^2 := by
    nlinarith only [hq,mul_nonneg (show 0 ≤ q+20 by linarith) (show 0 ≤ q+19 by linarith)]
  calc
    _ = (14400*(q+20)+8)*Y^3 := by ring
    _ < (10^6*(q+20)^2)*Y^3 := mul_lt_mul_of_pos_right hqCharge (by positivity)
    _ ≤ (10^6*(q+20)^2)*(Y+1)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY0.le (by linarith) _) (by positivity)
    _ ≤ J := hheight
    _ ≤ 1*(h*J) := by simpa only [_root_.one_mul] using mul_le_mul_of_nonneg_right hh hJ0.le

private theorem continuous_smoothingKernel_horizontal {y Y h t : ℝ}
    (hy : 0 < y) (hY : 0 < Y) (hh : 0 < h) (ht : t ≠ 0) :
    Continuous (fun x : ℝ => smoothingKernel y Y h ⟨x,t⟩) := by
  let w := fun x : ℝ => (⟨x,t⟩ : ℂ)
  have hw : Continuous w :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hp (a : ℝ) (ha : 0 < a) : Continuous (fun x => (a : ℂ)^(w x+1)) := by
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 ha.ne')]
    exact Complex.continuous_exp.comp (continuous_const.mul (hw.add continuous_const))
  have hzero (x : ℝ) : w x ≠ 0 := by
    intro h
    exact ht (congrArg Complex.im h)
  have hone (x : ℝ) : w x+1 ≠ 0 := by
    intro h
    exact ht (by simpa [w] using congrArg Complex.im h)
  exact ((hp Y hY).sub (hp y hy)).div ((continuous_const.mul hw).mul (hw.add continuous_const))
    (fun x => mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hh.ne') (hzero x)) (hone x))

theorem norm_weighted_horizontal_le {y Y h J t c : ℝ}
    (hy : 1 ≤ y) (hyY : y ≤ Y) (hh : 0 < h) (hJ : 0 < J) (ht : J ≤ |t|)
    (hclo : 1/4 ≤ c) (hchi : c ≤ 2) (F : ℝ → ℂ) (hF : Continuous F) :
    ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,t⟩ * F x‖ ≤
      (2*Y^3/(h*J^2))*(∫ x : ℝ in (1/4)..2, ‖F x‖) := by
  let C := 2*Y^3/(h*J^2)
  have hY0 : 0 < Y := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : Continuous (fun x => smoothingKernel y Y h ⟨x,t⟩) :=
    continuous_smoothingKernel_horizontal (by linarith) (by linarith) hh
      (abs_pos.1 (hJ.trans_le ht))
  refine (intervalIntegral.norm_integral_le_integral_norm hchi).trans ?_
  have hloc : (∫ x : ℝ in c..2, ‖smoothingKernel y Y h ⟨x,t⟩ * F x‖) ≤
      ∫ x : ℝ in c..2, C*‖F x‖ := by
    refine intervalIntegral.integral_mono_on hchi ((hK.mul hF).norm.intervalIntegrable _ _)
      ((continuous_const.mul hF.norm).intervalIntegrable _ _) ?_
    intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_smoothingKernel_le hy hyY hh hJ (z := ⟨x,t⟩) hx.2 ht) (norm_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hloc
  refine hloc.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact intervalIntegral.integral_mono_interval hclo hchi le_rfl
    (Filter.Eventually.of_forall fun x => norm_nonneg (F x))
    (hF.norm.intervalIntegrable _ _)

/-- One Euler-line tail, parameterized by positive distance from the real line.
The supplied function can be the (signed) logarithmic derivative on either
half of the line. -/
theorem euler_tail_le {y Y h T : ℝ} (hy : 1 ≤ y) (hyY : y ≤ Y)
    (hh : 0 < h) (hT : 0 < T) (sgn : ℝ) (hsgn : |sgn| = 1)
    (F : ℝ → ℂ) (hF : ContinuousOn F (Ioi T)) (hFn : ∀ t ∈ Ioi T, ‖F t‖ ≤ 2) :
    ‖∫ t in Ioi T, smoothingKernel y Y h ⟨2,sgn*t⟩ * F t‖ ≤ 4*Y^3/(h*T) := by
  let w := fun t : ℝ => (⟨2,sgn*t⟩ : ℂ)
  let C := 4*Y^3/h
  have hY0 : 0 < Y := by linarith
  have hw : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hp (a : ℝ) (ha : a ≠ 0) : Continuous (fun t => (a : ℂ)^(w t+1)) := by
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 ha)]
    exact Complex.continuous_exp.comp (continuous_const.mul (hw.add continuous_const))
  have hK : Continuous (fun t => smoothingKernel y Y h (w t)) := by
    refine ((hp Y (by linarith)).sub (hp y (by linarith))).div
      ((continuous_const.mul hw).mul (hw.add continuous_const)) (fun t => ?_)
    have hw0 : w t ≠ 0 := by intro hz; have he := congrArg Complex.re hz; norm_num [w] at he
    have hw1 : w t+1 ≠ 0 := by
      intro hz
      have he := congrArg Complex.re hz
      norm_num [w,Complex.add_re] at he
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hh.ne') hw0) hw1
  have hm : IntegrableOn (fun t => C*t ^ (-2 : ℝ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul C
  have hb (t : ℝ) (ht : t ∈ Ioi T) :
      ‖smoothingKernel y Y h (w t) * F t‖ ≤ C*t ^ (-2 : ℝ) := by
    have ht0 := hT.trans (mem_Ioi.1 ht)
    have htAbs : t ≤ |(w t).im| := by
      change t ≤ |sgn*t|
      rw [abs_mul,hsgn,_root_.one_mul,abs_of_pos ht0]
    have hbK := norm_smoothingKernel_le hy hyY hh ht0 (z := w t) (by rfl) htAbs
    rw [norm_mul]
    refine (mul_le_mul hbK (hFn t ht) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg ht0.le,show (2 : ℝ) = (2 : ℕ) by norm_num,Real.rpow_natCast]
    dsimp [C]
    field_simp
    ring
  have hI : IntegrableOn (fun t => smoothingKernel y Y h (w t)*F t) (Ioi T) :=
    Integrable.mono' hm ((hK.continuousOn.mul hF).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hb t ht))
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae hI.norm hm ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hb t ht))).trans_eq ?_
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hT]
  simp only [show (-2 : ℝ)+1 = -1 by norm_num,Real.rpow_neg_one,div_neg,div_one,neg_neg]
  dsimp [C]
  ring

private theorem continuous_phi_horizontal {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (leading δ : ℂ) (hL : leading ≠ 0) (t : ℝ) (ht : t ≠ 0)
    (hsep : ∀ i ∈ s, t ≠ (α i).im) :
    Continuous (fun x : ℝ => phi s α leading δ ⟨x,t⟩) := by
  let w := fun x : ℝ => (⟨x,t⟩ : ℂ)
  have hw : Continuous w :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hno (x : ℝ) (i : ι) (hi : i ∈ s) : w x ≠ α i := by
    intro he
    exact hsep i hi (congrArg Complex.im he)
  have h1 (x : ℝ) : w x-1 ≠ 0 := by
    intro he
    exact ht (congrArg Complex.im (sub_eq_zero.1 he))
  have hΦ (x : ℝ) : phi s α leading δ (w x) =
      -(∑ i ∈ s, (w x-α i)⁻¹)+δ/(w x-1) := by
    rw [phi,split_logDeriv _ _ _ _ hL (fun i hi => hno x i hi)]
  change Continuous (fun x => phi s α leading δ (w x))
  simp_rw [hΦ]
  exact (continuous_finsetSum s fun i hi =>
    (hw.sub continuous_const).inv₀ (fun x => sub_ne_zero.2 (hno x i hi))).neg.add
      (continuous_const.div (hw.sub continuous_const) h1)

/-- The selected horizontal logarithmic derivative norms, together with the
two scalar Euler tail allowances, pay less than one at the report height. -/
theorem split_horizontal_error {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (leading δ : ℂ) (hL : leading ≠ 0) {q J T y Y h c : ℝ}
    (hq : 1 ≤ q) (hJ : 1 ≤ J) (hT : J ≤ T) (hy : 1 ≤ y) (hyY : y ≤ Y) (hh : 1 ≤ h)
    (hclo : 1/4 ≤ c) (hchi : c ≤ 2)
    (hheight : 10^6*(q+20)^2*(Y+1)^3 ≤ J)
    (hsep : ∀ i ∈ s, T ≠ (α i).im ∧ -T ≠ (α i).im)
    (hnorm : (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,T⟩‖) +
        (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,-T⟩‖) ≤
      7200*Real.log (1600*q*(J+8)^2)) :
    ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,T⟩ * phi s α leading δ ⟨x,T⟩‖ +
      ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,-T⟩ * phi s α leading δ ⟨x,-T⟩‖ +
      8*Y^3/(h*J) < 1 := by
  have hJ0 : 0 < J := by linarith
  have hT0 := hJ0.trans_le hT
  have hTop : J ≤ |T| := by rwa [abs_of_pos hT0]
  have hBottom : J ≤ |-T| := by rwa [abs_neg]
  have hh0 : 0 < h := by linarith
  have htop :=
    norm_weighted_horizontal_le hy hyY hh0 hJ0 hTop hclo hchi _
      (continuous_phi_horizontal s α leading δ hL T hT0.ne' (fun i hi => (hsep i hi).1))
  have hbottom :=
    norm_weighted_horizontal_le hy hyY hh0 hJ0 hBottom hclo hchi _
      (continuous_phi_horizontal s α leading δ hL (-T) (neg_ne_zero.2 hT0.ne')
        (fun i hi => (hsep i hi).2))
  have hhoriz := add_le_add htop hbottom
  rw [← _root_.mul_add] at hhoriz
  have hY0 : 0 < Y := by linarith
  have htotal := hhoriz.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  exact (add_le_add htotal le_rfl).trans_lt (horizontal_error_budget hq hJ (hy.trans hyY) hh hheight)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalError
