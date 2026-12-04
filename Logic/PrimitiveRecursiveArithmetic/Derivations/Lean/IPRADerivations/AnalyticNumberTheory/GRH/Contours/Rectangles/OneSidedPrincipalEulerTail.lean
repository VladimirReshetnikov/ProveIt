import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedPrincipalPole
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedEulerLine

/-!
# The principal Euler tails for the one-sided contour
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrincipalEulerTail

open Complex DirichletCharacter MeasureTheory Set
open OneSidedPrincipalPole (logDeriv_principal_correction)
open OneSidedEulerLine (norm_neg_logDeriv_LFunction_le_two)
open OneSidedHorizontalError (euler_tail_le split_horizontal_error smoothingKernel)
open OneSidedLocalMajorant (phi)
open scoped Interval

/-- The principal log derivative is continuous on the Euler half-plane.
The removable regularization gives its continuity there. -/
theorem continuousOn_principal_negLogDeriv (q : ℕ) [NeZero q] :
    ContinuousOn (fun z => -deriv (LFunctionTrivChar q) z / LFunctionTrivChar q z)
      {z : ℂ | 1 < z.re} := by
  have hne (z : ℂ) (hz : z ∈ {w : ℂ | 1 < w.re}) : z ≠ 1 := by
    intro he
    change 1 < z.re at hz
    rw [he,Complex.one_re] at hz
    exact (_root_.lt_irrefl (1 : ℝ)) hz
  have hL (z : ℂ) (hz : z ∈ {w : ℂ | 1 < w.re}) : LFunctionTrivChar q z ≠ 0 :=
    LFunction_ne_zero_of_one_le_re 1 (Or.inr (hne z hz)) (LT.lt.le hz)
  have hF : ContinuousOn
      (fun z => -deriv (LFunctionTrivChar₁ q) z/LFunctionTrivChar₁ q z)
      {z : ℂ | 1 < z.re} :=
    (continuousOn_neg_logDeriv_LFunctionTrivChar₁ q).mono fun z hz => Or.inr (hL z hz)
  have hrec : ContinuousOn (fun z : ℂ => 1/(z-1)) {z : ℂ | 1 < z.re} :=
    continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
      (fun z hz => sub_ne_zero.mpr (hne z hz))
  exact (hF.add hrec).congr fun z hz => (logDeriv_principal_correction q (hne z hz) (hL z hz)).symm

theorem principal_euler_tail_le (q : ℕ) [NeZero q] {y Y h T : ℝ}
    (hy : 1 ≤ y) (hyY : y ≤ Y) (hh : 0 < h) (hT : 0 < T) (sign : ℝ)
    (hsgn : |sign| = 1) :
    ‖∫ t : ℝ in Ioi T, smoothingKernel y Y h ⟨2,sign*t⟩ *
      (-deriv (LFunctionTrivChar q) ⟨2,sign*t⟩ / LFunctionTrivChar q ⟨2,sign*t⟩)‖ ≤
      4*Y^3/(h*T) := by
  let w := fun t : ℝ => (⟨2,sign*t⟩ : ℂ)
  let F := fun t : ℝ => -deriv (LFunctionTrivChar q) (w t) / LFunctionTrivChar q (w t)
  have hw : Continuous w :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hF : ContinuousOn F (Ioi T) :=
    (continuousOn_principal_negLogDeriv q).comp hw.continuousOn
      (fun t _ => by change 1 < (2 : ℝ); norm_num)
  exact euler_tail_le hy hyY hh hT sign hsgn F hF
    (fun t _ => norm_neg_logDeriv_LFunction_le_two (1 : DirichletCharacter ℂ q) (z := w t) rfl)

/-- The same unit error bound for the principal factor. Both tails use
the actual principal L function at its given modulus. -/
theorem principal_horizontal_with_euler_tails (q : ℕ) [NeZero q]
    {ι : Type*} (s : Finset ι) (α : ι → ℂ) (lead : ℂ) (hL : lead ≠ 0)
    {J T y Y h c : ℝ} (hJ : 1 ≤ J) (hT : J ≤ T) (hy : 1 ≤ y) (hyY : y ≤ Y) (hh : 1 ≤ h)
    (hclo : 1/4 ≤ c) (hchi : c ≤ 2) (hheight : 10^6*(q+20)^2*(Y+1)^3 ≤ J)
    (hsep : ∀ i ∈ s, T ≠ (α i).im ∧ -T ≠ (α i).im)
    (hnorm : (∫ x : ℝ in (1/4)..2, ‖phi s α lead 1 ⟨x,T⟩‖) +
        (∫ x : ℝ in (1/4)..2, ‖phi s α lead 1 ⟨x,-T⟩‖) ≤
      7200*Real.log (1600*q*(J+8)^2)) :
    ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,T⟩ * phi s α lead 1 ⟨x,T⟩‖ +
      ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,-T⟩ * phi s α lead 1 ⟨x,-T⟩‖ +
      ‖∫ t : ℝ in Ioi T, smoothingKernel y Y h ⟨2,t⟩ *
        (-deriv (LFunctionTrivChar q) ⟨2,t⟩ / LFunctionTrivChar q ⟨2,t⟩)‖ +
      ‖∫ t : ℝ in Ioi T, smoothingKernel y Y h ⟨2,-t⟩ *
        (-deriv (LFunctionTrivChar q) ⟨2,-t⟩ / LFunctionTrivChar q ⟨2,-t⟩)‖ < 1 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hJ0 : 0 < J := by linarith
  have hT0 := hJ0.trans_le hT
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := by linarith
  have hplus := principal_euler_tail_le q hy hyY hh0 hT0 1 (by norm_num)
  have hminus := principal_euler_tail_le q hy hyY hh0 hT0 (-1) (by norm_num)
  simp only [MulOneClass.one_mul] at hplus
  simp only [neg_mul,MulOneClass.one_mul] at hminus
  have hcompare : 4*Y^3/(h*T) ≤ 4*Y^3/(h*J) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hT hh0.le)
  have hEdges := split_horizontal_error s α lead 1 hL hq hJ hT hy hyY hh hclo hchi
    hheight hsep hnorm
  have hdouble : 4*Y^3/(h*J)+4*Y^3/(h*J) = 8*Y^3/(h*J) := by ring
  linarith only [hEdges,hplus.trans hcompare,hminus.trans hcompare,hdouble]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrincipalEulerTail
