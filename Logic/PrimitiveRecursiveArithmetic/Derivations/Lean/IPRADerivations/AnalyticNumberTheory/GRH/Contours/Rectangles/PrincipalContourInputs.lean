import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalApproximantBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedPrincipalAverageBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticContourInputs

/-!
# Selected line budgets for the principal integrand

The checked disk magnitude and center margin select the same three
movable lines. The estimates include the principal pole at one through
the coefficient `1` in the logarithmic integrand.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalContourInputs

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open DirichletCharacter Metric Set
open scoped Interval BigOperators
open OneSidedSplitPolynomial (splitPolynomial)
open OneSidedLocalMajorant (phi)
open OneSidedLeftMesh (abscissa meshDivisions safetyRadius)
open OneSidedHorizontalMesh (height horizontalDivisions)
open QuarticTaylorContour (bins bottom weight)
open QuarticTaylorApproximation (anchor innerRadius left_disk_mem_inner_disk)
open PrincipalApproximantBounds (principal_approximant_disk_inputs)
open OneSidedRightEdgeError (rightErrorStage read_rightErrorStage)

/-- The original mesh selects report lines for a split approximation to the actual principal function. -/
theorem select_principal_lines {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α : ι → ℂ) (leading : ℂ) (q J H Y : ℕ) [NeZero q] (hJ : 1 ≤ J)
    (hApprox : ∀ z : ℂ, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
        ‖(splitPolynomial s α leading).eval z-LFunctionTrivChar₁ q z‖ ≤ 1/8) :
    let d := fun j : ℕ => Real.log (1600*(q : ℝ)*(j+8)^2)
    let N := meshDivisions s.card J Y
    let M := horizontalDivisions s.card
    ∃ a ≤ N, ∃ b ≤ M,
      let c := abscissa N a
      let T := height J M b
      c ∈ Icc (1/4) (3/8) ∧ T ∈ Icc (J : ℝ) (J+1) ∧
      (∀ i ∈ s, safetyRadius s.card < |c-(α i).re|) ∧
      (∀ i ∈ s, safetyRadius s.card < |T-(α i).im| ∧ safetyRadius s.card < |-T-(α i).im|) ∧
      (∑ v ∈ bins J, weight H v.1*(∫ t in bottom v..(bottom v+1),
        ‖phi s α leading 1 ⟨c,t⟩‖)) ≤ 2800*(∑ v ∈ bins J, weight H v.1*d v.1) ∧
      (∫ x : ℝ in (1/4)..2, ‖phi s α leading 1 ⟨x,T⟩‖)+
        (∫ x : ℝ in (1/4)..2, ‖phi s α leading 1 ⟨x,-T⟩‖) ≤ 7200*d J := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  refine QuadraticContourInputs.select_lines_from_disk_inputs s α leading 1 q J H Y hq hJ
    (by simp) ?_
  intro j hj c hcre hcim
  refine principal_approximant_disk_inputs q j (splitPolynomial s α leading) c hcre hcim ?_
  intro z hz
  have hj' : (j : ℝ) ≤ J := by exact_mod_cast hj
  exact hApprox z (left_disk_mem_inner_disk J hcre (hcim.trans (by linarith)) hz)

/-- The exact precision clock pays the bound required by the centered principal contour. -/
theorem principal_right_payment {n : ℕ} (J Y : PTm n) (e : Fin n → ℕ) {T : ℝ}
    (hTJ : T ≤ (termValue J e : ℝ)+1) :
    (1/2 : ℝ)^(termValue (rightErrorStage J Y) e)*(termValue Y e : ℝ)^2*(2*T) < 1 := by
  let s := rightErrorStage J Y
  let B := (termValue Y e : ℝ)^2
  have hB : 2*((termValue J e : ℝ)+1)*B < (2 : ℝ)^(termValue s e) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ))
      (2*(termValue J e+1)*(termValue Y e)^2)
    rw [show termValue s e = _ from read_rightErrorStage J Y e]
    dsimp only [B]
    exact_mod_cast h
  have hT := mul_le_mul_of_nonneg_right hTJ (show 0 ≤ 2*B by positivity)
  change (1/2 : ℝ)^(termValue s e)*B*(2*T) < 1
  rw [div_pow,one_pow,div_mul_eq_mul_div,MulOneClass.one_mul,div_mul_eq_mul_div]
  exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hT,hB])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalContourInputs
