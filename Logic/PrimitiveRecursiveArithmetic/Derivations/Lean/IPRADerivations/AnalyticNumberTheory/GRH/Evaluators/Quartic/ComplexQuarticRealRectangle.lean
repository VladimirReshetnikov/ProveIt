import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticNameMarginReading

/-!
# Uniform real rectangles from a certified quartic center

A single checked center margin can be used without testing each point of
an intersecting contour separately. On a sufficiently small rectangle,
the finite Dirichlet sum uses the elementary complex exponential
estimate at each positive integer. The same whole-period Dirichlet tail
then applies at both complex points. The dyadic stage and rectangle width
below are explicit functions of the original center inputs and margin.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticRealRectangle

open LeanProofs.ConciseIPRA (PTm)
open LeanProofs.ConciseIPRA.PTm (zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open ComplexQuarticTableReading (argument realArgument imaginaryArgument exactPrefix periodCutoff character_ne_principal)
open ComplexQuarticCauchyReading (Valid)
open ComplexQuarticNameMargin (guards)
open ComplexQuarticNameMarginReading (guard_valid LFunction_lower_of_guards)
open QuarticCharacterReading (character)
open scoped BigOperators

private theorem term_eq_exp (f : Nat → ℂ) (n : Nat) (hn : 0 < n) (z : ℂ) :
    LSeries.term f z n = f n * Complex.exp (-(Real.log (n : ℝ) : ℂ)*z) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_neg,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n : ℝ)), neg_mul]

private theorem term_change (f : Nat → ℂ) (n : Nat) (hn : 0 < n) (hf : ‖f n‖ ≤ 1) (z w : ℂ)
    (hw : 0 ≤ w.re) (hsmall : (n : ℝ)*‖z-w‖ ≤ 1) :
    ‖LSeries.term f z n - LSeries.term f w n‖ ≤ 2*(n : ℝ)*‖z-w‖ := by
  let L := (Real.log (n : ℝ) : ℂ)
  let u := -L*z
  let v := -L*w
  have hlog := Real.log_natCast_nonneg n
  have hlogN : Real.log (n : ℝ) ≤ n :=
    (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans (by linarith)
  have hdiff : u-v = -L*(z-w) := by dsimp only [u,v]; ring
  have ndiff : ‖u-v‖ = Real.log (n : ℝ)*‖z-w‖ := by
    rw [hdiff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  have hExp : ‖Complex.exp v‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply (Real.exp_le_one_iff).2
    change (-L*w).re ≤ 0
    have re : (-L*w).re = -Real.log (n : ℝ)*w.re := by
      simp only [L, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero]
      ring
    rw [re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hw
  have hx : ‖u-v‖ ≤ 1 := by
    rw [ndiff]
    exact (mul_le_mul_of_nonneg_right hlogN (norm_nonneg _)).trans hsmall
  have alg : Complex.exp u - Complex.exp v = Complex.exp v * (Complex.exp (u-v) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one, show v+(u-v)=u by ring]
  rw [term_eq_exp f n hn, term_eq_exp f n hn, ← mul_sub]
  change ‖f n*(Complex.exp u - Complex.exp v)‖ ≤ _
  rw [alg, norm_mul, norm_mul]
  calc
    ‖f n‖ * (‖Complex.exp v‖ * ‖Complex.exp (u-v)-1‖) ≤ ‖Complex.exp (u-v)-1‖ :=
      (mul_le_of_le_one_left (by positivity) hf).trans (mul_le_of_le_one_left (norm_nonneg _) hExp)
    _ ≤ 2*‖u-v‖ := Complex.norm_exp_sub_one_le hx
    _ ≤ 2*(n : ℝ)*‖z-w‖ := by
      rw [ndiff, _root_.mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlogN (norm_nonneg _)) (by positivity)

private theorem prefix_change (f : Nat → ℂ) (N : Nat) (hf : ∀ i, ‖f i‖ ≤ 1) (z w : ℂ)
    (hw : 0 ≤ w.re) (hsmall : (N : ℝ)*‖z-w‖ ≤ 1) :
    ‖exactPrefix f N z - exactPrefix f N w‖ ≤ 2*(N : ℝ)^2*‖z-w‖ := by
  simp only [exactPrefix, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range N, ‖LSeries.term f z (i+1) - LSeries.term f w (i+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, 2*(N : ℝ)*‖z-w‖ := by
      apply Finset.sum_le_sum
      intro i hi
      have hn : (↑(i+1) : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hi)
      have hs : (↑(i+1) : ℝ)*‖z-w‖ ≤ 1 := (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans hsmall
      exact (term_change f (i+1) (Nat.succ_pos i) (hf (i+1)) z w hw hs).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (norm_nonneg _))
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- A whole-period cutoff gives a uniform variation bound at arbitrary complex arguments. -/
theorem LFunction_change (m t : Nat) (hm : Nat.Prime (4*m+1)) (z w : ℂ) (B : ℝ)
    (hz : 1/2 ≤ z.re) (hw : 1/2 ≤ w.re) (hzB : ‖z‖ ≤ B) (hwB : ‖w‖ ≤ B)
    (hsmall : (periodCutoff (4*m+1) t : ℝ)*‖z-w‖ ≤ 1) :
    ‖(character m hm).LFunction z - (character m hm).LFunction w‖ ≤
      4*(4*m+1 : Nat)*B/(2 : ℝ)^t + 2*(periodCutoff (4*m+1) t : ℝ)^2*‖z-w‖ := by
  let q := 4*m+1
  let N := periodCutoff q t
  letI : NeZero q := ⟨by dsimp [q]; omega⟩
  let χ := character m hm
  let P := exactPrefix (χ ·) N
  have hq : 0 < q := by dsimp [q]; omega
  have hN : 0 < N := by dsimp [N,periodCutoff]; positivity
  have hsqrt : (2 : ℝ)^t ≤ (N.sqrt : ℝ) := by
    have hnat : 2^t ≤ N.sqrt := Nat.le_sqrt'.2 <| by
      change (2^t)^2 ≤ q*(2^t)^2
      simpa using Nat.mul_le_mul_right ((2^t)^2) hq
    exact_mod_cast hnat
  have hB0 := (norm_nonneg _).trans hzB
  have htail (s : ℂ) (hs : 1/2 ≤ s.re) (hsB : ‖s‖ ≤ B) : ‖χ.LFunction s - P s‖ ≤ 2*q*B/(2 : ℝ)^t := by
    have ht := OrderedDirichletSeries.norm_LFunction_sub_prefix_le_natSqrt (χ : ZMod q → ℂ)
      (χ.sum_eq_zero_of_ne_one (character_ne_principal m hm)) (fun x => χ.norm_le_one x) hs hsB hN
      (show q ∣ N from dvd_mul_right _ _)
    exact ht.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt)
  have hPw := prefix_change (χ ·) N (fun i => χ.norm_le_one i) z w (by linarith) hsmall
  calc
    ‖χ.LFunction z-χ.LFunction w‖ = ‖(χ.LFunction z-P z)+(P z-P w)+(P w-χ.LFunction w)‖ := by
      rw [sub_add_sub_cancel,sub_add_sub_cancel]
    _ ≤ (‖χ.LFunction z-P z‖+‖P z-P w‖)+‖P w-χ.LFunction w‖ :=
      (norm_add_le _ _).trans (_root_.add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2*q*B/(2 : ℝ)^t+2*(N : ℝ)^2*‖z-w‖)+2*q*B/(2 : ℝ)^t :=
      _root_.add_le_add (_root_.add_le_add (htail z hz hzB) hPw) (by rw [norm_sub_rev]; exact htail w hw hwB)
    _ = _ := by change _ = 4*(q : ℝ)*B/(2 : ℝ)^t+2*(N : ℝ)^2*‖z-w‖; ring

private def normBudget (a tpos tneg : Nat) : Nat := a+tpos+tneg+2

/-- Choose the common dyadic tail stage from the integer upper bound at the center. -/
def rectangleStage (m a tpos tneg D : Nat) : Nat :=
  (Nat.log 2 (16*(4*m+1)*normBudget a tpos tneg*D)).succ

/-- Uniform horizontal width and vertical radius in the standard-model rectangle. -/
noncomputable def rectangleWidth (m a tpos tneg D : Nat) : ℝ :=
  1/(16*(D : ℝ)*(periodCutoff (4*m+1) (rectangleStage m a tpos tneg D) : ℝ)^2)

theorem rectangleWidth_pos (m a tpos tneg D : Nat) (hD : 0 < D) : 0 < rectangleWidth m a tpos tneg D := by
  have hq : 0 < 4*m+1 := by omega
  have hN : 0 < periodCutoff (4*m+1) (rectangleStage m a tpos tneg D) := by unfold periodCutoff; positivity
  unfold rectangleWidth
  positivity

private theorem center_norm (a b tpos tneg den : Nat) (hb : 0 < b) (hd : 0 < den) :
    ‖argument a b tpos tneg den‖ ≤ (a : ℝ)+tpos+tneg := by
  let c := argument a b tpos tneg den
  have hcRe : c.re = (a : ℝ)/b := by simp [c,argument,realArgument,Complex.mul_re]
  have hcIm : c.im = ((tpos : ℝ)-tneg)/den := by simp [c,argument,imaginaryArgument,Complex.mul_im]
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hd' : (1 : ℝ) ≤ den := by exact_mod_cast hd
  have hre : |c.re| ≤ a := by
    rw [hcRe, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < (b : ℝ))).2
    simpa using mul_le_mul_of_nonneg_left hb' (show 0 ≤ (a : ℝ) by positivity)
  have him : |c.im| ≤ (tpos : ℝ)+tneg := by
    rw [hcIm,abs_div,abs_of_nonneg (by positivity : 0 ≤ (den : ℝ))]
    apply (div_le_iff₀ (by positivity : 0 < (den : ℝ))).2
    have habs : |(tpos : ℝ)-tneg| ≤ (tpos : ℝ)+tneg := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) tpos,Nat.cast_nonneg (α := ℝ) tneg]
    apply habs.trans
    simpa using mul_le_mul_of_nonneg_left hd' (show 0 ≤ (tpos : ℝ)+tneg by positivity)
  exact (Complex.norm_le_abs_re_add_abs_im c).trans (by linarith)

/-- A positive center margin gives one uniform margin at all real points of the explicit rectangle. -/
theorem LFunction_real_rectangle_margin (m a b tpos tneg den R D : Nat)
    (h : Valid m a b tpos tneg den R) (hD : 0 < D)
    (hcenter : 1/(D : ℝ) ≤ ‖(character m h.1).LFunction (argument a b tpos tneg den)‖)
    (z : ℂ)
    (hx₁ : (argument a b tpos tneg den).re ≤ z.re)
    (hx₂ : z.re ≤ (argument a b tpos tneg den).re+rectangleWidth m a tpos tneg D)
    (hy : |z.im-(argument a b tpos tneg den).im| ≤ rectangleWidth m a tpos tneg D) :
    1/(2*(D : ℝ)) ≤ ‖(character m h.1).LFunction z‖ := by
  let w := argument a b tpos tneg den
  let q := 4*m+1
  let t := rectangleStage m a tpos tneg D
  let N := periodCutoff q t
  let B := normBudget a tpos tneg
  let δ := rectangleWidth m a tpos tneg D
  have hq : 0 < q := by dsimp [q]; omega
  have hn : 0 < N := by dsimp [N,periodCutoff]; positivity
  have dn : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have nn : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have nnsq : (1 : ℝ) ≤ (N : ℝ)^2 := by nlinarith
  have hδ : δ = 1/(16*(D : ℝ)*(N : ℝ)^2) := rfl
  have hδ0 : 0 < δ := rectangleWidth_pos m a tpos tneg D hD
  have hδ1 : δ ≤ 1 := by
    rw [hδ]
    apply (div_le_one (by positivity)).2
    calc
      (1 : ℝ) ≤ 16*1*1 := by norm_num
      _ ≤ _ := by gcongr
  have hwre : 1/2 ≤ w.re := by
    have hb : (0 : ℝ) < b := by exact_mod_cast h.2.1
    have hba : (b : ℝ) ≤ 2*(a : ℝ) := by exact_mod_cast h.2.2.1
    have e : w.re = (a : ℝ)/b := by simp [w,argument,realArgument,Complex.mul_re]
    rw [e]
    exact (le_div_iff₀ hb).2 (by linarith)
  have hdist : ‖z-w‖ ≤ δ+δ := by
    refine (Complex.norm_le_abs_re_add_abs_im (z-w)).trans ?_
    have h := abs_of_nonneg (sub_nonneg.mpr hx₁)
    rw [Complex.sub_re,Complex.sub_im,h]
    exact _root_.add_le_add (by linarith) hy
  have hwB : ‖w‖ ≤ (B : ℝ) := by
    have c := center_norm a b tpos tneg den h.2.1 h.2.2.2.1
    dsimp only [B,normBudget]
    push_cast
    linarith
  have hzB : ‖z‖ ≤ (B : ℝ) := by
    have c := center_norm a b tpos tneg den h.2.1 h.2.2.2.1
    have triangle : ‖z‖ ≤ ‖z-w‖+‖w‖ := by simpa only [sub_add_cancel] using norm_add_le (z-w) w
    dsimp only [B,normBudget]
    push_cast
    linarith
  have quarter : 4*(N : ℝ)^2*δ = 1/(4*(D : ℝ)) := by rw [hδ]; field_simp; ring
  have small : (N : ℝ)*‖z-w‖ ≤ 1 := by
    have hn2 : (N : ℝ) ≤ (N : ℝ)^2 := by nlinarith
    calc
      _ ≤ (N : ℝ)*(δ+δ) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (2*(N : ℝ))*δ := by ring
      _ ≤ 4*(N : ℝ)^2*δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
      _ = 1/(4*(D : ℝ)) := quarter
      _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have htailPay : 16*(q : ℝ)*B*D ≤ (2 : ℝ)^t := by
    have ht : 16*q*B*D < 2^t := Nat.lt_pow_succ_log_self (by decide) _
    exact_mod_cast ht.le
  have htail : 4*(q : ℝ)*B/(2 : ℝ)^t ≤ 1/(4*(D : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [htailPay]
  have hfinite : 2*(N : ℝ)^2*‖z-w‖ ≤ 1/(4*(D : ℝ)) := by
    calc
      _ ≤ 2*(N : ℝ)^2*(δ+δ) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 4*(N : ℝ)^2*δ := by ring
      _ = _ := quarter
  have hdif := LFunction_change m t h.1 z w B (hwre.trans hx₁) hwre hzB hwB small
  have hrev := norm_sub_norm_le ((character m h.1).LFunction w) ((character m h.1).LFunction z)
  rw [norm_sub_rev] at hrev
  have invEq : (1 : ℝ)/(D : ℝ) = 1/(2*(D : ℝ))+1/(4*(D : ℝ))+1/(4*(D : ℝ)) := by field_simp; ring
  rw [invEq] at hcenter
  change ‖_‖ ≤ 4*(q : ℝ)*B/(2 : ℝ)^t+2*(N : ℝ)^2*‖z-w‖ at hdif
  linarith

/-- One certified finite center supplies a uniform lower margin and nonvanishing
for arbitrary complex points in the explicit right-grounded rectangle. -/
theorem LFunction_real_rectangle_margin_of_guards {k : Nat} (t m a b tpos tneg den R D : PTm k) (e : Fin k → Nat)
    (h : naturalTerms.Holds (guards t m a b zero zero tpos tneg tpos tneg den R zero D) e) :
    let m₀ := termValue m e
    let a₀ := termValue (a+zero) e
    let b₀ := termValue b e
    let tpos₀ := termValue tpos e
    let tneg₀ := termValue tneg e
    let den₀ := termValue den e
    let D₀ := termValue D e
    let valid := guard_valid t m a b zero zero tpos tneg tpos tneg den R zero D e h
    let center := argument a₀ b₀ tpos₀ tneg₀ den₀
    let width := rectangleWidth m₀ a₀ tpos₀ tneg₀ D₀
    ∀ z : ℂ, center.re ≤ z.re → z.re ≤ center.re + width → |z.im-center.im| ≤ width →
      (1/(2*(D₀ : ℝ)) ≤ ‖(character m₀ valid.1).LFunction z‖) ∧ (character m₀ valid.1).LFunction z ≠ 0 := by
  dsimp only
  intro z hx₁ hx₂ hy
  have hD : 0 < termValue D e := (StandardArithmetic.holds_le _ _ e).1 h.2.1
  have hl := LFunction_real_rectangle_margin _ _ _ _ _ _ _ _
    (guard_valid t m a b zero zero tpos tneg tpos tneg den R zero D e h) hD
    (LFunction_lower_of_guards t m a b zero zero tpos tneg tpos tneg den R zero D e h) z hx₁ hx₂ hy
  exact ⟨hl, norm_pos_iff.mp (_root_.lt_of_lt_of_le (by positivity) hl)⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticRealRectangle
