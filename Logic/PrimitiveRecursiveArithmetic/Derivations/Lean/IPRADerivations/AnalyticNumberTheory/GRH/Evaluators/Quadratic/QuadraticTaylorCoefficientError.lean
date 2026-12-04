import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientError

/-!
# Accuracy of the actual scheduled quadratic coefficients

The original whole-period cutoff and harmonic precision pay the
two halves of the same dyadic error as for the quartic coefficients.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorCoefficientError

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic
open StandardGaussian (readGaussian)
open QuarticTaylorCoefficientReading (eval_anchor logObservation)
open QuarticTaylorCoefficientProgram (logStage logCost log_stage_budget)
open QuarticTaylorCoefficientError (finite_head_error_of_norm_le_one)
open QuarticTaylorApproximation (anchor outerRadius)
open QuarticDirichletCoefficients (prefixCutoff prefixCoefficient nonprincipal_coefficient_error_dyadic)
open QuadraticCharacterReading (character character_ne_principal)
open QuadraticTaylorCoefficient (cutoff scheduledCoefficientF read_scheduled)
open scoped Fm BigOperators

/-- Ordinary value of the actual four-input primitive-recursive evaluator. -/
noncomputable def computedCoefficient (q J s j : ℕ) : ℂ :=
  readGaussian (ConciseIPRA.PTm.app scheduledCoefficientF
    ![var 0,var 1,var 2,var 3]) ![q,J,s,j]

/-- The literal quadratic coefficient evaluator attains the prescribed
dyadic approximation accuracy at the report anchor. -/
theorem computedCoefficient_error (q J s j : ℕ) (hq : Nat.Prime q) (hq₂ : q ≠ 2) :
    letI : NeZero q := ⟨hq.ne_zero⟩
    ‖computedCoefficient q J s j-
      FiniteCauchyApproximation.coefficient (character q hq).LFunction (anchor J : ℂ) (outerRadius J) j‖ ≤
        1/(2 : ℝ)^s := by
  letI : NeZero q := ⟨hq.ne_zero⟩
  let e : Fin 4 → ℕ := ![q,J,s,j]
  let N₀ : PTm 4 := cutoff (var 0) (var 1) (var 2)
  let p₀ : PTm 4 := logStage N₀ (var 3) (var 2)
  let N := prefixCutoff q J (s+1)
  let p := termValue p₀ e
  let χ := character q hq
  have hχ : χ ≠ 1 := character_ne_principal q hq hq₂
  have hN : termValue N₀ e = N := by
    dsimp only [N₀]
    rw [cutoff,eval_mul,eval_mul,eval_add,eval_anchor,eval_pw,eval_two,eval_succ]
    rfl
  have hcost : 2^s*(N*j*N^j) ≤ 2^p := by
    have h := (holds_le _ _ e).1 (naturalTerms_sound
      (log_stage_budget (Γ := []) N₀ (var 3) (var 2)) e (by simp))
    rw [logCost,eval_mul,eval_mul,eval_mul,eval_pw,eval_pw,eval_pw,eval_two,hN] at h
    exact h
  have hcost' : (2 : ℝ)^s*((N : ℝ)*(j : ℝ)*(N : ℝ)^j) ≤ (2 : ℝ)^p := by exact_mod_cast hcost
  have hread : computedCoefficient q J s j =
      ∑ i ∈ Finset.range N, (χ (i+1 : ℕ)/(((i+1 : ℕ) : ℂ)^(anchor J)*(j.factorial : ℂ))) *
        (-(logObservation p (i+1) : ℂ))^j := by
    have h := read_scheduled (var 0 : PTm 4) (var 1) (var 2) (var 3) e
      (show Nat.Prime (termValue (var 0 : PTm 4) e) from hq)
    dsimp only at h
    rw [hN] at h
    exact h
  have hfinite : ‖computedCoefficient q J s j-prefixCoefficient (χ ·) (anchor J) N j‖ ≤
      1/(2 : ℝ)^(s+1) := by
    rw [hread]
    refine (finite_head_error_of_norm_le_one (χ ·) (fun i => χ.norm_le_one i) N p (anchor J) j).trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [_root_.one_mul,pow_succ,show (N : ℝ)*(j : ℝ)*(N : ℝ)^j*(2^s*2) =
      2*(2^s*((N : ℝ)*(j : ℝ)*(N : ℝ)^j)) by ring]
    exact (mul_le_mul_of_nonneg_left hcost' (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have htail := nonprincipal_coefficient_error_dyadic χ hχ J (s+1) j
  rw [norm_sub_rev] at htail
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((_root_.add_le_add hfinite htail).trans_eq ?_)
  rw [pow_succ]
  field_simp
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorCoefficientError
