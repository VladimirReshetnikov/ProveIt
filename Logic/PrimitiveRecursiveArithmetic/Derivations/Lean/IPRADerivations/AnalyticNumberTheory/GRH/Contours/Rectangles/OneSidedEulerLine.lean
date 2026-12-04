import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.OneSidedHorizontalError
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Uniform Euler-line logarithmic derivative bound

The Dirichlet-series expansion is dominated by the elementary integral
comparison for the exponent (-3/2).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedEulerLine

open MeasureTheory Metric Set OneSidedHorizontalError OneSidedLocalMajorant
open scoped LSeries.notation ArithmeticFunction.vonMangoldt Interval

private theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hlog2 := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x/2 by positivity)
  rw [Real.log_div hs.ne' (by norm_num)] at h
  conv_lhs => rw [← Real.sq_sqrt hx.le, Real.log_pow]
  push_cast
  linarith

private theorem power_tsum_le_two :
    (∑' n : ℕ, ((n+2 : ℕ) : ℝ)^(-3/2 : ℝ)) ≤ 2 := by
  let f := fun x : ℝ => x ^ (-3/2 : ℝ)
  have hi : IntegrableOn f (Ioi (1 : ℝ)) := integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hanti : AntitoneOn f (Ici 1) := by
    intro x hx z _ hxz
    exact Real.rpow_le_rpow_of_nonpos (_root_.lt_of_lt_of_le zero_lt_one hx) hxz (by norm_num)
  have hpos : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ f t := fun t ht =>
    Real.rpow_nonneg ((_root_.lt_trans (show (0 : ℝ) < 1 by norm_num) ht).le) _
  have h := AntitoneOn.tsum_comp_add_le_integral (f := f) 1
    (by simpa using hanti) (by simpa using hi) (by simpa using hpos)
  have he : (∫ x in Ioi (1 : ℝ), f x) = 2 := by
    dsimp [f]
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
  exact h.trans_eq (by simpa using he)

set_option maxHeartbeats 800000 in
/-- The uniform bound on the actual (negative) logarithmic derivative
required by both Euler-line tails in the report. -/
theorem norm_neg_logDeriv_LFunction_le_two {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z.re = 2) :
    ‖-deriv χ.LFunction z / χ.LFunction z‖ ≤ 2 := by
  have hRe : 1 < z.re := by rw [hz]; norm_num
  rw [χ.deriv_LFunction_eq_deriv_LSeries hRe,χ.LFunction_eq_LSeries hRe,
    ← χ.LSeries_twist_vonMangoldt_eq hRe]
  let f : ℕ → ℂ := ↗χ * ↗Λ
  have hs := χ.LSeriesSummable_twist_vonMangoldt hRe
  change ‖∑' n : ℕ, LSeries.term f z n‖ ≤ 2
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  have hshift : Summable (fun n : ℕ => ‖LSeries.term f z (n+1)‖) :=
    (summable_nat_add_iff 1).2 hs.norm
  have hshift2 : Summable (fun n : ℕ => ‖LSeries.term f z (n+2)‖) :=
    (summable_nat_add_iff 2).2 hs.norm
  have h0 : ‖LSeries.term f z 0‖ = 0 := by simp
  have h1 : ‖LSeries.term f z 1‖ = 0 := by
    rw [LSeries.term_of_ne_zero (by norm_num)]
    change ‖(χ ((1 : ℕ) : ZMod q) * ((Λ 1 : ℝ) : ℂ)) / (((1 : ℕ) : ℂ)^z)‖ = 0
    simp
  rw [hs.norm.tsum_eq_zero_add,hshift.tsum_eq_zero_add,h0,h1,_root_.zero_add,_root_.zero_add]
  have hpow : Summable (fun n : ℕ => ((n+2 : ℕ) : ℝ)^(-3/2 : ℝ)) := by
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-3/2 : ℝ)) (Ici 1) := by
      intro x hx w _ hxw
      exact Real.rpow_le_rpow_of_nonpos (_root_.lt_of_lt_of_le zero_lt_one hx) hxw (by norm_num)
    refine (summable_nat_add_iff 2).2 (AntitoneOn.summable_of_integrableOn_Ioi (N := 1)
      (by simpa using hanti) (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)) ?_)
    intro t ht
    have ht' : (1 : ℝ) < t := by simpa only [mem_Ioi,Nat.cast_one] using ht
    exact Real.rpow_nonneg ((_root_.lt_trans (show (0 : ℝ) < 1 by norm_num) ht').le) _
  refine (Summable.tsum_le_tsum ?_ hshift2 hpow).trans power_tsum_le_two
  intro n
  let k := n+2
  have hk : 0 < (k : ℝ) := by positivity
  rw [LSeries.norm_term_eq,if_neg (by omega),hz,Real.rpow_two]
  have ha : ‖f k‖ ≤ Real.log k := by
    change ‖χ k * ((Λ k : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
      ArithmeticFunction.vonMangoldt_le_log
  refine (div_le_div_of_nonneg_right (ha.trans (log_le_sqrt hk)) (sq_nonneg (k : ℝ))).trans_eq ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_two,← Real.rpow_sub hk]
  norm_num [k]

/-- The Euler-line tail of a nonprincipal character, for either sign of
the imaginary coordinate. -/
theorem actual_euler_tail_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {y Y h T : ℝ}
    (hy : 1 ≤ y) (hyY : y ≤ Y) (hh : 0 < h) (hT : 0 < T) (sgn : ℝ)
    (hsgn : |sgn| = 1) :
    ‖∫ t : ℝ in Ioi T, smoothingKernel y Y h ⟨2,sgn*t⟩ *
      (-deriv χ.LFunction ⟨2,sgn*t⟩ / χ.LFunction ⟨2,sgn*t⟩)‖ ≤ 4*Y^3/(h*T) := by
  let w := fun t : ℝ => (⟨2,sgn*t⟩ : ℂ)
  let F := fun t : ℝ => -deriv χ.LFunction (w t) / χ.LFunction (w t)
  have hw : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hmap : MapsTo w (Ioi T) {s | χ.LFunction s ≠ 0} := by
    intro t _
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num [w])
  have hF : ContinuousOn F (Ioi T) :=
    (DirichletCharacter.continuousOn_neg_logDeriv_LFunction_of_nontriv hχ).comp hw.continuousOn hmap
  exact euler_tail_le hy hyY hh hT sgn hsgn F hF (fun t _ => norm_neg_logDeriv_LFunction_le_two χ rfl)

/-- At a horizontal height selected for the split and at the original report
scale, the sum of the two edge errors and two actual Euler-line tails is
strictly less than one. -/
theorem split_horizontal_with_euler_tails {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {ι : Type*} (s : Finset ι) (α : ι → ℂ) (leading : ℂ) (hL : leading ≠ 0)
    {J T y Y h c : ℝ} (hJ : 1 ≤ J) (hT : J ≤ T) (hy : 1 ≤ y) (hyY : y ≤ Y) (hh : 1 ≤ h)
    (hclo : 1/4 ≤ c) (hchi : c ≤ 2) (hheight : 10^6*(q+20)^2*(Y+1)^3 ≤ J)
    (hsep : ∀ i ∈ s, T ≠ (α i).im ∧ -T ≠ (α i).im)
    (hnorm : (∫ x : ℝ in (1/4)..2, ‖phi s α leading 0 ⟨x,T⟩‖) +
        (∫ x : ℝ in (1/4)..2, ‖phi s α leading 0 ⟨x,-T⟩‖) ≤
      7200*Real.log (1600*q*(J+8)^2)) :
    ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,T⟩ * phi s α leading 0 ⟨x,T⟩‖ +
      ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,-T⟩ * phi s α leading 0 ⟨x,-T⟩‖ +
      ‖∫ t : ℝ in Ioi T, smoothingKernel y Y h ⟨2,t⟩ *
        (-deriv χ.LFunction ⟨2,t⟩ / χ.LFunction ⟨2,t⟩)‖ +
      ‖∫ t : ℝ in Ioi T, smoothingKernel y Y h ⟨2,-t⟩ *
        (-deriv χ.LFunction ⟨2,-t⟩ / χ.LFunction ⟨2,-t⟩)‖ < 1 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hJ0 : 0 < J := by linarith
  have hT0 := hJ0.trans_le hT
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := by linarith
  have hplus := actual_euler_tail_le χ hχ hy hyY hh0 hT0 1 (by norm_num)
  have hminus := actual_euler_tail_le χ hχ hy hyY hh0 hT0 (-1) (by norm_num)
  simp only [_root_.one_mul] at hplus
  simp only [_root_.neg_mul,_root_.one_mul] at hminus
  have hcompare : 4*Y^3/(h*T) ≤ 4*Y^3/(h*J) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hT hh0.le)
  have hEdges := split_horizontal_error s α leading 0 hL hq hJ hT hy hyY hh hclo hchi
    hheight hsep hnorm
  have hdouble : 4*Y^3/(h*J)+4*Y^3/(h*J) = 8*Y^3/(h*J) := by ring
  linarith only [hEdges,hplus.trans hcompare,hminus.trans hcompare,hdouble]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedEulerLine
