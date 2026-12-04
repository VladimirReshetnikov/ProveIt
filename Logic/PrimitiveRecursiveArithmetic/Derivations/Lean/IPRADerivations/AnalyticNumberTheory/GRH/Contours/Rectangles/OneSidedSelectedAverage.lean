import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedSignedAverage

/-!
# Evaluate the selected contour bound on the exact Euler line
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSelectedAverage

open Complex MeasureTheory Set
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_im)
open OneSidedRectangleIntegral (rectIntegral)
open OneSidedSplitPolynomial (splitPolynomial)
open OneSidedRectangleResidues (crossed)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedEulerLine (norm_neg_logDeriv_LFunction_le_two split_horizontal_with_euler_tails)
open QuarticTaylorContourResidues (smoothingKernel_right)
open OneSidedLocalMajorant (phi)
open OneSidedPrimeAverage (finitePrimePowerStep euler_smoothed_stepAverage_exact integrable_euler_smoothingKernel)
open OneSidedSignedAverage (signed_integral_budget)
open scoped Interval BigOperators

private theorem eulerPoint_eq (t : ℝ) : eulerPoint t = ⟨2,t⟩ :=
  Complex.ext (eulerPoint_re t) (eulerPoint_im t)

/-- Combine the signed and numerical contour inputs for the selected
rectangle with the exact prime-power average. -/
theorem selected_smoothed_average_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (ids : Finset ℕ) (α : ℕ → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (y Y : ℕ) (h : ℝ) (hy : 1 ≤ y) (hyY : y ≤ Y) (hh' : 1 ≤ h)
    {J c T : ℝ} (hJ : 1 ≤ J) (hT : J ≤ T) (hclo : 1/4 ≤ c) (hc₂ : c ≤ 2)
    (hheight : 10^6*((q : ℝ)+20)^2*((Y : ℝ)+1)^3 ≤ J)
    (hsep : ∀ i ∈ ids, T ≠ (α i).im ∧ -T ≠ (α i).im)
    (hn : (∫ x : ℝ in (1/4)..2, ‖phi ids α lead 0 ⟨x,T⟩‖)+
      (∫ x : ℝ in (1/4)..2, ‖phi ids α lead 0 ⟨x,-T⟩‖) ≤
        7200*Real.log (1600*(q : ℝ)*(J+8)^2))
    (hrightP : ∀ t : ℝ, |t| ≤ T → (splitPolynomial ids α lead).eval ⟨2,t⟩ ≠ 0) :
    let F := χ.LFunction
    let K := smoothingKernel y Y h
    let f := fun t : ℝ => K (eulerPoint t)*(-deriv F (eulerPoint t)/F (eulerPoint t))
    let g := fun z : ℂ => phi ids α lead 0 z*K z
    let res := ∑ i ∈ crossed ids α c 2 (-T) T, K (α i)
    rectIntegral g c 2 (-T) T = -((2 : ℂ)*Real.pi*I)*res →
    ‖∫ t in -T..T, g (eulerPoint t)-f t‖ < 1 →
    ‖(∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep χ Y v)/(h : ℂ)‖ ≤
      (∑ i ∈ crossed ids α c 2 (-T) T, ‖K (α i)‖)+
        (‖∫ t in -T..T, phi ids α lead 0 ⟨c,t⟩*K ⟨c,t⟩‖ + 2)/(2*Real.pi) := by
  let P := splitPolynomial ids α lead
  let F := χ.LFunction
  let K := smoothingKernel y Y h
  let f := fun t : ℝ => K (eulerPoint t)*(-deriv F (eulerPoint t)/F (eulerPoint t))
  let g := fun z : ℂ => phi ids α lead 0 z*K z
  let res := ∑ i ∈ crossed ids α c 2 (-T) T, K (α i)
  intro F₀ K₀ f₀ g₀ res₀ hsign hrerr
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hyY' : (y : ℝ) ≤ Y := by exact_mod_cast hyY
  have hy₀ : (0 : ℝ) < y := zero_lt_one.trans_le hy'
  have hY₀ : (0 : ℝ) < Y := hy₀.trans_le hyY'
  have hh₀ : (0 : ℝ) < h := zero_lt_one.trans_le hh'
  have hT₀ : 0 ≤ T := (_root_.zero_le_one.trans hJ).trans hT
  have heuler : Continuous eulerPoint := by unfold eulerPoint; fun_prop
  have hKc : Continuous (fun t : ℝ => K (eulerPoint t)) := by
    rw [← continuousOn_univ]
    exact (smoothingKernel_right y Y h hy₀ hY₀ hh₀).continuousOn.comp
      heuler.continuousOn (fun t _ => by simp)
  have hFc : Continuous (fun t : ℝ => -deriv F (eulerPoint t)/F (eulerPoint t)) := by
    rw [← continuousOn_univ]
    exact (DirichletCharacter.continuousOn_neg_logDeriv_LFunction_of_nontriv hχ).comp
      heuler.continuousOn (fun t _ => χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simp))
  have hfi : Integrable f := by
    have hKi := integrable_euler_smoothingKernel hy₀ hY₀ hh₀
    refine (hKi.norm.mul_const 2).mono' (hKc.mul hFc).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      change ‖K (eulerPoint t)*(-deriv F (eulerPoint t)/F (eulerPoint t))‖ ≤ ‖K (eulerPoint t)‖*2
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_neg_logDeriv_LFunction_le_two χ (eulerPoint_re t)) (norm_nonneg _)
  have hgi : IntervalIntegrable (fun t : ℝ => g (eulerPoint t)) volume (-T) T := by
    have hden : ∀ t ∈ Icc (-T) T, P.eval (eulerPoint t) ≠ 0 := fun t ht => by
      rw [eulerPoint_eq]
      exact hrightP t (abs_le.2 ht)
    have hcont : ContinuousOn (fun t : ℝ =>
        (-(P.derivative.eval (eulerPoint t))/P.eval (eulerPoint t))*K (eulerPoint t)) (Icc (-T) T) :=
      (((P.derivative.continuous.comp heuler).neg.continuousOn.div
        (P.continuous.comp heuler).continuousOn hden).mul hKc.continuousOn)
    apply ContinuousOn.intervalIntegrable_of_Icc (neg_le_self hT₀)
    apply hcont.congr
    intro t _
    change phi ids α lead 0 (eulerPoint t)*K (eulerPoint t) =
      -(P.derivative.eval (eulerPoint t))/P.eval (eulerPoint t)*K (eulerPoint t)
    rw [phi,zero_div,AddZeroClass.add_zero,logDeriv_apply]
    change -(deriv (fun z => P.eval z) (eulerPoint t)/P.eval (eulerPoint t))*K (eulerPoint t) =
      -(P.derivative.eval (eulerPoint t))/P.eval (eulerPoint t)*K (eulerPoint t)
    rw [Polynomial.deriv, neg_div]
  have hoth :
      ‖∫ x : ℝ in c..2, g ⟨x,T⟩‖+‖∫ x : ℝ in c..2, g ⟨x,-T⟩‖+
      ‖∫ t : ℝ in Ioi T, f t‖+‖∫ t : ℝ in Ioi T, f (-t)‖ < 1 := by
    simpa only [g,f,F,K,eulerPoint_eq,_root_.mul_comm] using
      split_horizontal_with_euler_tails χ hχ ids α lead hlead hJ hT hy' hyY' hh'
        hclo hc₂ hheight hsep hn
  have hnorm := signed_integral_budget hfi hgi hsign hrerr hoth
  have hav :
      (∫ t : ℝ, f t)/((2*Real.pi : ℝ) : ℂ) =
        (∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep χ Y v)/(h : ℂ) :=
    euler_smoothed_stepAverage_exact χ y Y hy hyY hh₀
  rw [hav] at hnorm
  have hres : ‖res‖ ≤ ∑ i ∈ crossed ids α c 2 (-T) T, ‖K (α i)‖ := norm_sum_le _ _
  exact hnorm.trans (_root_.add_le_add hres le_rfl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSelectedAverage
