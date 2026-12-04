import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedPrincipalEulerTail
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedSignedAverage

/-!
# The centered principal average on a certified rectangle

A checked regularized comparison on the right edge consumes the same
unit error as in the nonprincipal branch. The contour identity supplies
the linear main term and records genuine repeated polynomial roots by
their separate indices.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrincipalAverageBudget

open Complex DirichletCharacter MeasureTheory Set
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_im)
open OneSidedRectangleIntegral (rectIntegral boundary)
open OneSidedRectangleResidues (crossed)
open OneSidedSplitPolynomial (splitPolynomial)
open OneSidedLocalMajorant (phi)
open OneSidedPrincipalPole (logDeriv_principal_euler_line split_principal_smoothing_residues
  principal_unsmoothing_bound)
open OneSidedPrincipalEulerTail (continuousOn_principal_negLogDeriv principal_horizontal_with_euler_tails)
open OneSidedRightEdgeError (kernel_norm_right)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedEulerLine (norm_neg_logDeriv_LFunction_le_two)
open OneSidedPrimeAverage (finitePrimePowerStep euler_smoothed_stepAverage_exact integrable_euler_smoothingKernel)
open OneSidedSignedAverage (signed_centered_integral_budget)
open QuarticTaylorContourResidues (smoothingKernel_right)
open scoped BigOperators Interval

private theorem eulerPoint_eq (t : ℝ) : eulerPoint t = ⟨2,t⟩ :=
  Complex.ext (eulerPoint_re t) (eulerPoint_im t)

/-- The reciprocal correction cancels exactly in the right-side
discrepancy with the regularized principal function. -/
theorem principal_right_difference (q : ℕ) [NeZero q] {ι : Type*}
    (s : Finset ι) (α : ι → ℂ) (lead : ℂ) (t : ℝ) :
    let z := eulerPoint t
    let F := LFunctionTrivChar₁ q
    let P := splitPolynomial s α lead
    phi s α lead 1 z-(-deriv (LFunctionTrivChar q) z/LFunctionTrivChar q z) =
      -(P.derivative.eval z/P.eval z-deriv F z/F z) := by
  change phi s α lead 1 (eulerPoint t)-
      (-deriv (LFunctionTrivChar q) (eulerPoint t)/LFunctionTrivChar q (eulerPoint t)) = _
  rw [← logDeriv_principal_euler_line q t, phi, logDeriv_apply, Polynomial.deriv, neg_div]
  ring

/-- The actual principal prime average, centered at y+h/2, is bounded
by the left edge, the finite crossed sum, and the two paid errors.
The only analytic approximation input is the regularized comparison
on the chosen right edge. -/
theorem principal_centered_average_bound
    (q : ℕ) [NeZero q] {ι : Type*} (s : Finset ι) (α : ι → ℂ) (lead : ℂ)
    (y H : ℕ) (hy : 1 ≤ y) (hH : 1 ≤ H)
    {J c T ε : ℝ} (hJ : 1 ≤ J) (hT : J ≤ T) (hc : c ∈ Icc (1/4 : ℝ) (3/8))
    (hheight : 10^6*((q : ℝ)+20)^2*((y+H : ℕ)+1 : ℝ)^3 ≤ J)
    (hsep : ∀ i ∈ s, T ≠ (α i).im ∧ -T ≠ (α i).im)
    (hnorm : (∫ x : ℝ in (1/4)..2, ‖phi s α lead 1 ⟨x,T⟩‖) +
      (∫ x : ℝ in (1/4)..2, ‖phi s α lead 1 ⟨x,-T⟩‖) ≤
         7200*Real.log (1600*(q : ℝ)*(J+8)^2))
    (hP : ∀ z ∈ boundary c 2 (-T) T, (splitPolynomial s α lead).eval z ≠ 0)
    (hcmp : ∀ t : ℝ, |t| ≤ T →
      let z := eulerPoint t
      let P := splitPolynomial s α lead
      let F := LFunctionTrivChar₁ q
      ‖P.derivative.eval z/P.eval z-deriv F z/F z‖ ≤ ε)
    (hpay : ε*((y+H : ℕ) : ℝ)^2*(2*T) < 1) :
    let Y := y+H
    let K := smoothingKernel y Y H
    ‖(∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep (1 : DirichletCharacter ℂ q) Y v)/(H : ℂ)-
        ((y : ℝ)+(H : ℝ)/2 : ℝ)‖ ≤
      (∑ i ∈ crossed s α c 2 (-T) T, ‖K (α i)‖)+
        (‖∫ t in -T..T, phi s α lead 1 ⟨c,t⟩*K ⟨c,t⟩‖+2)/(2*Real.pi) := by
  let Y := y+H
  let K := smoothingKernel y Y H
  let P := splitPolynomial s α lead
  let F := LFunctionTrivChar q
  let R := LFunctionTrivChar₁ q
  let f := fun t : ℝ => K (eulerPoint t)*(-deriv F (eulerPoint t)/F (eulerPoint t))
  let g := fun z : ℂ => phi s α lead 1 z*K z
  let res := ∑ i ∈ crossed s α c 2 (-T) T, K (α i)
  let M : ℂ := ((y : ℝ)+(H : ℝ)/2 : ℝ)
  have hyY : y ≤ Y := Nat.le_add_right _ _
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hyY' : (y : ℝ) ≤ Y := by exact_mod_cast hyY
  have hh' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hy₀ : (0 : ℝ) < y := zero_lt_one.trans_le hy'
  have hY₀ : (0 : ℝ) < Y := hy₀.trans_le hyY'
  have hh₀ : (0 : ℝ) < H := zero_lt_one.trans_le hh'
  have hY' : (Y : ℝ) = (y : ℝ)+H := Nat.cast_add y H
  have hT₀ : 0 < T := zero_lt_one.trans_le (hJ.trans hT)
  have hc₂ : c ≤ 2 := by linarith [hc.2]
  have hsign : rectIntegral g c 2 (-T) T = -((2 : ℂ)*Real.pi*I)*(res-M) := by
    have hsign' := split_principal_smoothing_residues s α lead hc hT₀ hy₀ hh₀ hP
    have hE : smoothingKernel y ((y : ℝ)+H) H = K := by unfold K; rw [hY']
    change rectIntegral (fun z => phi s α lead 1 z*smoothingKernel y ((y : ℝ)+H) H z) c 2 (-T) T =
      ((2 : ℂ)*Real.pi*I)*(M-∑ i ∈ crossed s α c 2 (-T) T, smoothingKernel y ((y : ℝ)+H) H (α i)) at hsign'
    rw [hE] at hsign'
    change rectIntegral g c 2 (-T) T = _ at hsign'
    rw [hsign']
    unfold res
    ring
  have heuler : Continuous eulerPoint := by unfold eulerPoint; fun_prop
  have hKc : Continuous (fun t : ℝ => K (eulerPoint t)) := by
    rw [← continuousOn_univ]
    exact (smoothingKernel_right y Y H hy₀ hY₀ hh₀).continuousOn.comp
      heuler.continuousOn (fun t _ => by simp)
  have hFc : Continuous (fun t : ℝ => -deriv F (eulerPoint t)/F (eulerPoint t)) := by
    rw [← continuousOn_univ]
    exact (continuousOn_principal_negLogDeriv q).comp heuler.continuousOn
      (fun t _ => by change 1 < (eulerPoint t).re; simp)
  have hfi : Integrable f := by
    have hKi := integrable_euler_smoothingKernel hy₀ hY₀ hh₀
    refine (hKi.norm.mul_const 2).mono' (hKc.mul hFc).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      change ‖K (eulerPoint t)*(-deriv F (eulerPoint t)/F (eulerPoint t))‖ ≤ ‖K (eulerPoint t)‖*2
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_neg_logDeriv_LFunction_le_two (1 : DirichletCharacter ℂ q) (eulerPoint_re t))
        (norm_nonneg _)
  have hpoly (t : ℝ) (ht : t ∈ Icc (-T) T) : P.eval (eulerPoint t) ≠ 0 := by
    apply hP
    exact Or.inr (Complex.mem_reProdIm.2 ⟨by rw [eulerPoint_re]; simp, by rwa [eulerPoint_im]⟩)
  have hgi : IntervalIntegrable (fun t : ℝ => g (eulerPoint t)) volume (-T) T := by
    have hrec : Continuous (fun t : ℝ => 1/(eulerPoint t-1)) := by
      refine continuous_const.div (heuler.sub continuous_const) (fun t => sub_ne_zero.mpr ?_)
      intro he
      have ht := congrArg Complex.re he
      norm_num at ht
    have hp : ContinuousOn (fun t : ℝ =>
        -(P.derivative.eval (eulerPoint t)/P.eval (eulerPoint t))) (Icc (-T) T) :=
      ((P.derivative.continuous.comp heuler).continuousOn.div
         (P.continuous.comp heuler).continuousOn hpoly).neg
    apply ContinuousOn.intervalIntegrable_of_Icc (neg_le_self hT₀.le)
    refine ((hp.add hrec.continuousOn).mul hKc.continuousOn).congr ?_
    intro t _
    change phi s α lead 1 (eulerPoint t)*K (eulerPoint t) =
      (-(P.derivative.eval (eulerPoint t)/P.eval (eulerPoint t))+1/(eulerPoint t-1))*K (eulerPoint t)
    rw [phi,logDeriv_apply,Polynomial.deriv]
  have hrerr : ‖∫ t in -T..T, g (eulerPoint t)-f t‖ < 1 := by
    have hpoint (t : ℝ) (ht : t ∈ Ι (-T) T) :
        ‖g (eulerPoint t)-f t‖ ≤ ε*(Y : ℝ)^2 := by
      rw [uIoc_of_le (neg_le_self hT₀.le)] at ht
      have hm := hcmp t (abs_le.2 ⟨ht.1.le,ht.2⟩)
      change ‖P.derivative.eval (eulerPoint t)/P.eval (eulerPoint t)-
        deriv R (eulerPoint t)/R (eulerPoint t)‖ ≤ ε at hm
      have hE : g (eulerPoint t)-f t =
        (phi s α lead 1 (eulerPoint t)-(-deriv F (eulerPoint t)/F (eulerPoint t)))*K (eulerPoint t) := by
        dsimp only [g,f]
        ring
      rw [hE,norm_mul,principal_right_difference q s α lead t,norm_neg]
      exact mul_le_mul hm (kernel_norm_right hy₀ hh₀ hY' t) (norm_nonneg _) ((norm_nonneg _).trans hm)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpoint).trans_lt ?_
    rw [show |T-(-T)| = 2*T by rw [abs_of_nonneg (by linarith)]; ring]
    exact hpay
  have hlead : lead ≠ 0 := by
    intro he
    apply hP ⟨c,-T⟩
    · simp [boundary,mem_reProdIm,hc₂]
    · rw [OneSidedSplitPolynomial.eval_splitPolynomial,he,MulZeroClass.zero_mul]
  have hoth :
      ‖∫ x : ℝ in c..2, g ⟨x,T⟩‖+‖∫ x : ℝ in c..2, g ⟨x,-T⟩‖+
      ‖∫ t : ℝ in Ioi T, f t‖+‖∫ t : ℝ in Ioi T, f (-t)‖ < 1 := by
    simpa only [g,f,K,F,eulerPoint_eq,_root_.mul_comm] using
      principal_horizontal_with_euler_tails q s α lead hlead hJ hT hy' hyY' hh'
        hc.1 hc₂ hheight hsep hnorm
  have hnormed := signed_centered_integral_budget hfi hgi hsign hrerr hoth
  have hav :
      (∫ t : ℝ, f t)/((2*Real.pi : ℝ) : ℂ) =
        (∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep (1 : DirichletCharacter ℂ q) Y v)/(H : ℂ) :=
    euler_smoothed_stepAverage_exact (1 : DirichletCharacter ℂ q) y Y hy hyY hh₀
  rw [hav] at hnormed
  have hres : ‖res‖ ≤ ∑ i ∈ crossed s α c 2 (-T) T, ‖K (α i)‖ := norm_sum_le _ _
  exact hnormed.trans (_root_.add_le_add hres le_rfl)

/-- With the two original contour charges, unsmoothing gives the same
6500 bound with the exact linear principal term subtracted. -/
theorem principal_unsmoothing_6500 {q : ℕ} (χ : DirichletCharacter ℂ q) (y H L : ℕ)
    (hy : 100 ≤ y) (hH : 0 < H) (hL : 8 ≤ L)
    (hsmall : (H : ℝ) ≤ (11/10)*Real.sqrt y)
    (hlog : Real.log (y+H : ℕ) ≤ L)
    (haverage :
      ‖(∫ v : ℝ in (y : ℝ)..((y+H : ℕ) : ℝ), finitePrimePowerStep χ (y+H) v)/(H : ℂ)-
        ((y : ℝ)+(H : ℝ)/2 : ℝ)‖ ≤ (5740+323)*Real.sqrt y*(L : ℝ)^2+2) :
    ‖(∑ n ∈ Finset.range (y+1), χ n*(ArithmeticFunction.vonMangoldt n : ℝ))-(y : ℂ)‖ ≤
      6500*Real.sqrt y*(L : ℝ)^2 := by
  have hbound := principal_unsmoothing_bound χ y H hH
  have hL' : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have hy' : (100 : ℝ) ≤ y := by exact_mod_cast hy
  have hs := Real.sqrt_le_sqrt hy'
  rw [show (100 : ℝ) = 10^2 by norm_num, Real.sqrt_sq (by norm_num)] at hs
  have hpay : (H : ℝ)*Real.log (y+H : ℕ)+(H : ℝ)/2 ≤ Real.sqrt y*(L : ℝ)^2 := by
    have hM : (11/10 : ℝ)*((L : ℝ)+1/2) ≤ (L : ℝ)^2 := by
      nlinarith only [hL',mul_nonneg (sub_nonneg.mpr hL') (Nat.cast_nonneg (α := ℝ) L)]
    have hlog' := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) H)
    have hsmall' := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (L : ℝ)+1/2 by positivity)
    have hM' := mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg (y : ℝ))
    nlinarith only [hlog',hsmall',hM']
  have htwo : (2 : ℝ) ≤ Real.sqrt y*(L : ℝ)^2 := by
    have hp : (64 : ℝ) ≤ (L : ℝ)^2 := by nlinarith only [hL']
    nlinarith only [mul_le_mul hs hp (by norm_num : (0 : ℝ) ≤ 64) (Real.sqrt_nonneg (y : ℝ))]
  linarith only [hbound,haverage,hpay,htwo,show 0 ≤ Real.sqrt y*(L : ℝ)^2 from by positivity]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrincipalAverageBudget
