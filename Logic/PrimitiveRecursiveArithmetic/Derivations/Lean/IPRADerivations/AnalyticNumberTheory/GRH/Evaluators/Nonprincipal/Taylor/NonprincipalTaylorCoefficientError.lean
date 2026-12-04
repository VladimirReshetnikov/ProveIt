import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorCoefficientProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientError

/-!
# Accuracy of an arbitrary nonprincipal coefficient row

The finite coefficient budget pays for the character observations and
for the harmonic logarithms separately. The original modulus is used
in the whole-period tail, including at composite moduli.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCoefficientError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open DirichletCharacter StandardArithmetic
open StandardGaussian (readGaussian)
open QuarticDirichletCoefficients (prefixCoefficient prefixCutoff nonprincipal_coefficient_error_dyadic)
open QuarticTaylorCoefficientReading (eval_anchor logObservation)
open QuarticTaylorCoefficientProgram (logStage logCost log_stage_budget)
open QuarticTaylorCoefficientError (finite_head_error_of_norm_le_one)
open NonprincipalTaylorCoefficientProgram (cutoff valuePrecision scheduledCoefficientF read_scheduled)
open QuarticTaylorApproximation (anchor outerRadius)
open FiniteCauchyApproximation (coefficient)
open scoped BigOperators Fm

variable {k : ℕ}

private noncomputable def finiteHarmonic (f : ℕ → ℂ) (N p a j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N, (f (i+1)/(((i+1 : ℕ) : ℂ)^a*(j.factorial : ℂ)))*
    (-(logObservation p (i+1) : ℂ))^j

private theorem harmonic_weight_norm (N p a j i : ℕ) (hi : i < N) :
    ‖(-(logObservation p (i+1) : ℂ))^j‖/‖(((i+1 : ℕ) : ℂ)^a*(j.factorial : ℂ))‖ ≤ (N : ℝ)^j := by
  have hi₀ : 0 < i+1 := Nat.succ_pos i
  have hlog := HarmonicLogReading.harmonic_gap_log_bounds (i+1) (4*2^p) hi₀ (by positivity)
  change 0 ≤ logObservation p (i+1) ∧ logObservation p (i+1) ≤ Real.log (i+1 : ℕ) ∧ _ at hlog
  have hi' : ((i+1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hi
  have hroot : logObservation p (i+1) ≤ (N : ℝ) := hlog.2.1.trans
    ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [hi']))
  rw [norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog.1,
    norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  have hden : (1 : ℝ) ≤ (((i+1 : ℕ) : ℝ)^a*(j.factorial : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hi₀)) (by exact_mod_cast Nat.factorial_pos j)
  exact (div_le_self (pow_nonneg hlog.1 _) hden).trans (pow_le_pow_left₀ hlog.1 hroot _)

private theorem finite_row_error (f g : ℕ → ℂ) (N p a j : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ i < N, ‖f (i+1)-g (i+1)‖ ≤ δ) :
    ‖finiteHarmonic f N p a j-finiteHarmonic g N p a j‖ ≤ (N : ℝ)*(N : ℝ)^j*δ := by
  unfold finiteHarmonic
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range N, δ*(N : ℝ)^j := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [← sub_mul,← sub_div,norm_mul,norm_div,div_mul_eq_mul_div]
      rw [mul_div_assoc]
      exact mul_le_mul (hd i (Finset.mem_range.1 hi)) (by simpa only [norm_mul] using harmonic_weight_norm N p a j i (Finset.mem_range.1 hi))
        (by positivity) hδ
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

/-- The literal scheduled coefficient approximates the actual L-function
at the given positive modulus, under the uniform table-entry enclosure. -/
theorem scheduled_coefficient_error (C q J s j : PTm k) (e : Fin k → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hrows : ∀ r < termValue q e, ‖readGaussian (entry C (num r)) e-χ (r : ℕ)‖ ≤
      1/(2 : ℝ)^(termValue (valuePrecision q J s j) e)) :
    ‖readGaussian (ConciseIPRA.PTm.app scheduledCoefficientF ![C,q,J,s,j]) e-
      coefficient χ.LFunction (anchor (termValue J e) : ℂ) (outerRadius (termValue J e)) (termValue j e)‖ ≤
      1/(2 : ℝ)^(termValue s e) := by
  let q' := termValue q e
  let J' := termValue J e
  let s' := termValue s e
  let j' := termValue j e
  let N₀ := cutoff q J s
  let N := termValue N₀ e
  let p := termValue (logStage N₀ j s) e
  let b := termValue (GaussianRootSchedule.binaryLength (N₀*pw N₀ j)) e
  let v := termValue (valuePrecision q J s j) e
  let f := fun a : ℕ => readGaussian (entry C (num (a%q'))) e
  let g : ℕ → ℂ := (χ ·)
  have hq : 0 < q' := Nat.pos_of_ne_zero (NeZero.ne q')
  have hN : N = prefixCutoff q' J' (s'+1) := by
    have hOne : termValue (one : PTm k) e = 1 := rfl
    simp only [N,N₀,cutoff,prefixCutoff,eval_mul,eval_add,eval_anchor,eval_pw,eval_succ,hOne]
    rfl
  have hcost : 2^s'*(N*j'*N^j') ≤ 2^p := by
    have h := (holds_le _ _ e).1 (naturalTerms_sound (log_stage_budget (Γ := []) N₀ j s) e (by simp))
    rw [logCost,eval_mul,eval_mul,eval_mul,eval_pw,eval_pw,eval_pw,eval_two] at h
    exact h
  have hcost' : (2 : ℝ)^s'*((N : ℝ)*(j' : ℝ)*(N : ℝ)^j') ≤ (2 : ℝ)^p := by exact_mod_cast hcost
  have hlog : ‖finiteHarmonic g N p (anchor J') j'-prefixCoefficient g (anchor J') N j'‖ ≤
      1/(2 : ℝ)^(s'+2) := by
    refine (finite_head_error_of_norm_le_one g (fun n => χ.norm_le_one n) N p (anchor J') j').trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [pow_add,_root_.one_mul]
    nlinarith only [hcost']
  have hb : N*N^j' ≤ 2^b := by
    have h := (holds_le _ _ e).1 (naturalTerms_sound (Γ := [])
      (GaussianRootSchedule.binary_length_correct (N₀*pw N₀ j)).andE₁ e (by simp))
    rw [eval_mul,eval_pw,eval_pw,eval_two] at h
    exact h
  have hb' : (N : ℝ)*(N : ℝ)^j' ≤ (2 : ℝ)^b := by exact_mod_cast hb
  have hv : v = s'+2+b := by unfold v valuePrecision; rw [eval_add,eval_add,eval_two]
  have hδ : ∀ i < N, ‖f (i+1)-g (i+1)‖ ≤ 1/(2 : ℝ)^v := by
    intro i _
    have h := hrows ((i+1)%q') (Nat.mod_lt _ hq)
    change ‖readGaussian (entry C (num ((i+1)%q'))) e-χ (((i+1)%q' : ℕ) : ZMod q')‖ ≤ _ at h
    rw [ZMod.natCast_mod] at h
    exact h
  have hval : ‖finiteHarmonic f N p (anchor J') j'-finiteHarmonic g N p (anchor J') j'‖ ≤
      1/(2 : ℝ)^(s'+2) := by
    refine (finite_row_error f g N p (anchor J') j' (by positivity) hδ).trans ?_
    rw [mul_one_div,hv,pow_add]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [_root_.one_mul]
    exact (mul_le_mul_of_nonneg_right hb' (by positivity)).trans_eq (_root_.mul_comm _ _)
  have htail := nonprincipal_coefficient_error_dyadic χ hχ J' (s'+1) j'
  rw [← hN,norm_sub_rev] at htail
  rw [read_scheduled C q J s j e hq]
  change ‖finiteHarmonic f N p (anchor J') j'-_‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (finiteHarmonic g N p (anchor J') j') _).trans ?_
  refine (_root_.add_le_add hval ((norm_sub_le_norm_sub_add_norm_sub _ (prefixCoefficient g (anchor J') N j') _).trans
    (_root_.add_le_add hlog htail))).trans_eq ?_
  rw [show s'+2 = (s'+1)+1 from rfl,pow_succ,pow_succ]
  field_simp
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCoefficientError
