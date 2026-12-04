import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRationalGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorBudgets

/-!
# Principal comparison precision

A primitive-recursive precision term uses the principal derivative cap
and pays both denominator margins and the requested quotient accuracy.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightPrecision

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open DirichletCharacter Polynomial StandardArithmetic
open StandardGaussianFiniteFolds (eval_numeral)
open QuarticTaylorBudgets (strictBinaryLength read_strictBinaryLength)
open QuarticTaylorApproximation (anchor innerRadius)
open PrincipalApproximantBounds (derivativeCap)
open PrincipalRightRationalGrid (GridCertified log_derivative_error_of_certified_box)
open ComplexQuarticBoxCover (InBox)

variable {n : ℕ}

def comparisonCost (q J D : ℕ) : ℕ := 1024*D+8*D^2*derivativeCap q J

def comparisonPrecision (q J D k : ℕ) : ℕ :=
  k+3+(Nat.log 2 (4*D+comparisonCost q J D)).succ

/-- Literal comparison clock for the principal branch. -/
def precision (q J D s : PTm n) : PTm n :=
  let cap := num 262144*q*pw (J+num 14) two
  let cost := num 1024*D+num 8*pw D two*cap
  s+num 3+strictBinaryLength (num 4*D+cost)

theorem read_precision (q J D s : PTm n) (e : Fin n → ℕ) :
    termValue (precision q J D s) e =
      comparisonPrecision (termValue q e) (termValue J e) (termValue D e) (termValue s e) := by
  unfold precision comparisonPrecision comparisonCost derivativeCap
  simp only [eval_add,eval_mul,eval_pw,eval_two,eval_numeral,read_strictBinaryLength]
  rfl

theorem precision_ge_three (q J D s : PTm n) (e : Fin n → ℕ) :
    3 ≤ termValue (precision q J D s) e := by
  rw [read_precision,comparisonPrecision]
  omega

theorem comparison_payment (q J D k : ℕ) (hD : 0 < D) :
    let e := comparisonPrecision q J D k
    (1/2 : ℝ)^e ≤ 1/(4*(D : ℝ)) ∧
    (comparisonCost q J D : ℝ)*(1/2 : ℝ)^e ≤ (1/2 : ℝ)^k := by
  let e := comparisonPrecision q J D k
  let l := (Nat.log 2 (4*D+comparisonCost q J D)).succ
  let A := 4*D+comparisonCost q J D
  have hA : (A : ℝ) ≤ (2 : ℝ)^l := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) A).le
  have hpow : (1/2 : ℝ)^e ≤ (1/2 : ℝ)^k/(2 : ℝ)^l := by
    change (1/2 : ℝ)^(k+3+l) ≤ _
    rw [pow_add, show (1/2 : ℝ)^l = ((2 : ℝ)^l)⁻¹ by simp only [one_div,inv_pow],
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) (by positivity)
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.2 hD
  have hDle : 4*(D : ℝ) ≤ (A : ℝ) := by
    have h : 4*D ≤ A := Nat.le_add_right _ _
    exact_mod_cast h
  have hCost : (comparisonCost q J D : ℝ) ≤ (A : ℝ) := by
    have h : comparisonCost q J D ≤ A := Nat.le_add_left _ _
    exact_mod_cast h
  refine ⟨hpow.trans ?_,(mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans ?_⟩
  · exact (div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (hDle.trans hA))
  · rw [← mul_div_assoc]
    refine (div_le_iff₀ (by positivity : (0 : ℝ) < 2^l)).2 ?_
    exact (mul_le_mul_of_nonneg_right (hCost.trans hA) (by positivity)).trans_eq (_root_.mul_comm _ _)

/-- A split approximant at the literal clock has the requested accuracy at every certified point. -/
theorem scheduled_log_derivative (q J L H D s : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (hL : 0 < termValue L e) (hD : 0 < termValue D e)
    (hHJ : termValue H e ≤ termValue J e+8)
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue H e) (termValue D e))
    (P : Polynomial ℂ)
    (happrox : ∀ z, ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) →
      ‖P.eval z-LFunctionTrivChar₁ (termValue q e) z‖ ≤ (1/2 : ℝ)^(termValue (precision q J D s) e))
    {z : ℂ} (hz : InBox (termValue L e) (termValue H e) z) :
    let F := LFunctionTrivChar₁ (termValue q e)
    1/(4*(termValue D e : ℝ)) ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv F z/F z‖ ≤ (1/2 : ℝ)^(termValue s e) := by
  let K := termValue (precision q J D s) e
  have hK := read_precision q J D s e
  have hpay := comparison_payment (termValue q e) (termValue J e) (termValue D e) (termValue s e) hD
  have hsmall : (1/2 : ℝ)^K ≤ 1/(4*(termValue D e : ℝ)) := by unfold K; rw [hK]; exact hpay.1
  obtain ⟨hm,herr⟩ := log_derivative_error_of_certified_box (termValue q e) (termValue J e)
    (termValue L e) (termValue H e) (termValue D e) hL hD hHJ hc P hsmall happrox hz
  refine ⟨hm,herr.trans ?_⟩
  have h := hpay.2
  unfold comparisonCost at h
  push_cast at h
  simpa only [K,hK] using h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightPrecision
