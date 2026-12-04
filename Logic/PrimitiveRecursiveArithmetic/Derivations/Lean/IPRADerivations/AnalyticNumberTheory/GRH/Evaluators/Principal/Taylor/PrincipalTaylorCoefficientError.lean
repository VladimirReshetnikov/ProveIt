import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCoefficientProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientError

/-!
# Accuracy of the scheduled principal coefficients

The additional harmonic observation bits pay for the anchor multiplication.
Absolute convergence pays for the regularized Dirichlet tail.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCoefficientError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open DirichletCharacter StandardArithmetic
open StandardGaussian (readGaussian)
open QuarticTaylorCoefficientReading (eval_anchor logObservation)
open QuarticTaylorCoefficientProgram (logStage logCost log_stage_budget)
open QuarticTaylorCoefficientError (finite_head_error_of_norm_le_one)
open QuarticDirichletCoefficients (prefixCoefficient)
open PrincipalTaylorCoefficientProgram (cutoff headStage headApprox scheduledCoefficientF
  read_headApprox read_scheduled)
open PrincipalDirichletCoefficients (headCoefficient coefficient_error)
open scoped Fm BigOperators

variable {k : ℕ}

private theorem eval_one (e : Fin k → ℕ) : termValue (one : PTm k) e = 1 := rfl

private theorem read_head_error (q J s j : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    ‖readGaussian (headApprox q J s j) e-
      prefixCoefficient ((1 : DirichletCharacter ℂ (termValue q e)) ·)
        (QuarticTaylorApproximation.anchor (termValue J e)) (termValue (cutoff J s) e) (termValue j e)‖ ≤
      1/(2 : ℝ)^(termValue (headStage J s) e+1) := by
  let T := cutoff J s
  let b := headStage J s
  let N := termValue T e
  let p := termValue (logStage T j b) e
  let d := termValue b e
  let i := termValue j e
  have hcost : 2^d*(N*i*N^i) ≤ 2^p := by
    have h := (holds_le _ _ e).1 (naturalTerms_sound (log_stage_budget (Γ := []) T j b) e (by simp))
    rw [logCost,eval_mul,eval_mul,eval_mul,eval_pw,eval_pw,eval_pw,eval_two] at h
    exact h
  have hcost' : (2 : ℝ)^d*((N : ℝ)*(i : ℝ)*(N : ℝ)^i) ≤ (2 : ℝ)^p := by exact_mod_cast hcost
  rw [read_headApprox q J s j e hq]
  let χ := (1 : DirichletCharacter ℂ (termValue q e))
  refine (finite_head_error_of_norm_le_one (χ ·) (fun n => χ.norm_le_one n) N p
    (QuarticTaylorApproximation.anchor (termValue J e)) i).trans ?_
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [_root_.one_mul,pow_succ,show (N : ℝ)*(i : ℝ)*(N : ℝ)^i*(2^d*2) =
    2*(2^d*((N : ℝ)*(i : ℝ)*(N : ℝ)^i)) by ring]
  exact (mul_le_mul_of_nonneg_left hcost' (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- The ordinary value of the four-input primitive-recursive evaluator. -/
noncomputable def computedCoefficient (q J s j : ℕ) : ℂ :=
  readGaussian (ConciseIPRA.PTm.app scheduledCoefficientF ![var 0,var 1,var 2,var 3]) ![q,J,s,j]

/-- The actual compiled principal coefficient reaches the requested dyadic accuracy. -/
theorem computedCoefficient_error (q J s j : ℕ) [NeZero q] :
    ‖computedCoefficient q J s j-
      FiniteCauchyApproximation.coefficient (LFunctionTrivChar₁ q)
        (QuarticTaylorApproximation.anchor J : ℂ) (QuarticTaylorApproximation.outerRadius J) j‖ ≤
      1/(2 : ℝ)^s := by
  let a := QuarticTaylorApproximation.anchor J
  let N := (a+2)*2^(s+1)
  let e : Fin 4 → ℕ := ![q,J,s,j]
  let q₀ : PTm 4 := var 0
  let J₀ : PTm 4 := var 1
  let s₀ : PTm 4 := var 2
  let j₀ : PTm 4 := var 3
  let b := termValue (headStage J₀ s₀) e
  have hq : 0 < termValue q₀ e := Nat.pos_of_ne_zero (NeZero.ne q)
  have hN : termValue (cutoff J₀ s₀) e = N := by
    rw [cutoff,eval_mul,eval_pw,eval_two,eval_succ,eval_add,eval_anchor,eval_two]
    rfl
  have hcost : 2^s*a ≤ 2^b := by
    have h := (holds_le _ _ e).1 (naturalTerms_sound (Γ := [])
      (GaussianRootSchedule.binary_length_correct (QuarticTaylorCoefficientProgram.anchor J₀)).andE₁ e (by simp))
    rw [eval_pw,eval_two,eval_anchor] at h
    unfold b headStage
    rw [eval_add,pow_add]
    exact Nat.mul_le_mul_left _ h
  have hcost' : (2 : ℝ)^s*(a : ℝ) ≤ (2 : ℝ)^b := by exact_mod_cast hcost
  have hpay : (a : ℝ)*(1/(2 : ℝ)^(b+1)) ≤ 1/(2 : ℝ)^(s+1) := by
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [_root_.one_mul,pow_succ,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right hcost' (by norm_num : 0 ≤ (2 : ℝ))]
  have hareal : (1 : ℝ) ≤ a := by linarith [QuarticTaylorApproximation.anchor_ge J]
  have hnorm : ‖(a : ℂ)-1‖ = (a : ℝ)-1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hareal)]
  let f : ℕ → ℂ := ((1 : DirichletCharacter ℂ q) ·)
  let C := prefixCoefficient f a N
  let V := fun i : PTm 4 => readGaussian (headApprox q₀ J₀ s₀ i) e
  have hc (i : PTm 4) : ‖V i-C (termValue i e)‖ ≤ 1/(2 : ℝ)^(b+1) := by
    have h := read_head_error q₀ J₀ s₀ i e hq
    rw [hN] at h
    exact h
  have hread : computedCoefficient q J s j =
      ((a : ℂ)-1)*V j₀+(if j = 0 then 0 else V (monus j₀ one)) := by
    exact read_scheduled q₀ J₀ s₀ j₀ e
  have hfinite : ‖computedCoefficient q J s j-headCoefficient q a N j‖ ≤ 1/(2 : ℝ)^(s+1) := by
    rw [hread]
    cases j with
    | zero =>
      change ‖((a : ℂ)-1)*V j₀+(if (0 : ℕ) = 0 then 0 else V (monus j₀ one))-
        ((a : ℂ)-1)*C 0‖ ≤ _
      rw [if_pos rfl,_root_.add_zero,← mul_sub,norm_mul,hnorm]
      have hcur := hc j₀
      refine (mul_le_mul_of_nonneg_left hcur (sub_nonneg.mpr hareal)).trans ?_
      exact (mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) (by positivity)).trans hpay
    | succ i =>
      change ‖((a : ℂ)-1)*V j₀+(if i+1 = 0 then 0 else V (monus j₀ one))-
        (((a : ℂ)-1)*C (i+1)+C i)‖ ≤ _
      rw [if_neg (Nat.succ_ne_zero i),_root_.add_sub_add_comm,← mul_sub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,hnorm]
      have hp := hc (monus j₀ one)
      have hpv : termValue (monus j₀ one) e = i := by rw [eval_monus,eval_one]; rfl
      rw [hpv] at hp
      have hcur := hc j₀
      have hh := _root_.add_le_add (mul_le_mul_of_nonneg_left hcur (sub_nonneg.mpr hareal)) hp
      have hsum : ((a : ℝ)-1)*(1/(2 : ℝ)^(b+1))+1/(2 : ℝ)^(b+1) =
          (a : ℝ)*(1/(2 : ℝ)^(b+1)) := by ring
      exact hh.trans (hsum.trans_le hpay)
  have hN₀ : 0 < N := Nat.mul_pos (Nat.succ_pos (a+1)) (Nat.pow_pos (by decide))
  have ht := coefficient_error q J N j hN₀
  have ht' : ‖headCoefficient q a N j-FiniteCauchyApproximation.coefficient (LFunctionTrivChar₁ q)
      (a : ℂ) (QuarticTaylorApproximation.outerRadius J) j‖ ≤ 1/(2 : ℝ)^(s+1) := by
    rw [norm_sub_rev]
    refine ht.trans_eq ?_
    change ((a : ℝ)+2)/(N : ℝ) = _
    unfold N
    push_cast
    field_simp
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((_root_.add_le_add hfinite ht').trans_eq ?_)
  rw [pow_succ]
  field_simp
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCoefficientError
