import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticDirichletCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.SplitPolynomialPerturbation

/-!
# Quantitative correctness of the computed quartic Taylor coefficients

The analytic tail and the replacement of every logarithm by its literal
harmonic observation both use explicit budgets. The latter budget is
computed by the object-language bounded binary search.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorCoefficientError

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open StandardArithmetic
open StandardGaussian (readGaussian readGaussian_congr)
open QuarticTaylorCoefficientReading
open QuarticTaylorCoefficientProgram (cutoff logStage logCost scheduledCoefficient scheduledCoefficientF
  scheduled_coefficient_at log_stage_budget)
open QuarticTaylorApproximation (anchor outerRadius)
open QuarticDirichletCoefficients (prefixCoefficient prefixCutoff coefficient_error_dyadic)
open QuarticCharacterReading (character)
open scoped BigOperators Fm

private theorem norm_log_power_error (p n N j : ℕ) (hn : 0 < n) (hnN : n ≤ N) :
    ‖(-(logObservation p n : ℂ))^j-(-(Real.log n : ℂ))^j‖ ≤
      (j : ℝ)*(1/(4*(2 : ℝ)^p))*(N : ℝ)^j := by
  have hh := HarmonicLogReading.harmonic_gap_log_bounds n (4*2^p) hn (by positivity)
  change 0 ≤ logObservation p n ∧ logObservation p n ≤ Real.log n ∧
    Real.log n-logObservation p n ≤ 1/((4*2^p : ℕ) : ℝ) at hh
  push_cast at hh
  have hln : Real.log n ≤ (N : ℝ) := by
    refine (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans ?_
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    linarith only [hnN']
  have habs : ‖-(logObservation p n : ℂ)-(-(Real.log n : ℂ))‖ ≤ 1/(4*(2 : ℝ)^p) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs,neg_sub_neg,abs_of_nonneg (sub_nonneg.2 hh.2.1)]
    exact hh.2.2
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn.trans_le hnN
  have hprod := SplitPolynomialPerturbation.norm_prod_sub_prod_le
    (Finset.range j) (fun _ => -(logObservation p n : ℂ)) (fun _ => -(Real.log n : ℂ))
    hN (show (0 : ℝ) ≤ 1/(4*(2 : ℝ)^p) by positivity)
    (fun _ _ => by
      rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh.1]
      exact hh.2.1.trans hln)
    (fun _ _ => by
      rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hh.1.trans hh.2.1)]
      exact hln)
    (fun _ _ => habs)
  simpa only [Finset.prod_const, Finset.card_range] using hprod

/-- The finite logarithm substitution cost depends only on the unit bound
for the chosen character values. -/
theorem finite_head_error_of_norm_le_one (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (N p a j : ℕ) :
    ‖(∑ i ∈ Finset.range N,
      (f (i+1)/(((i+1 : ℕ) : ℂ)^a*(j.factorial : ℂ)))*
        (-(logObservation p (i+1) : ℂ))^j) - prefixCoefficient f a N j‖ ≤
      (N : ℝ)*(j : ℝ)*(N : ℝ)^j/(4*(2 : ℝ)^p) := by
  let A (i : ℕ) := f (i+1 : ℕ)/(((i+1 : ℕ) : ℂ)^(a)*(j.factorial : ℂ))
  have hsum : prefixCoefficient f (a) N j =
      ∑ i ∈ Finset.range N, A i*(-(Real.log (i+1 : ℕ) : ℂ))^j := by
    unfold prefixCoefficient
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold A
    rw [← div_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
    ring
  change ‖(∑ i ∈ Finset.range N, A i*(-(logObservation p (i+1) : ℂ))^j)-
    prefixCoefficient f (a) N j‖ ≤ _
  rw [hsum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range N, (j : ℝ)*(1/(4*(2 : ℝ)^p))*(N : ℝ)^j := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_sub,norm_mul]
      have hfactor : ‖A i‖ ≤ 1 := by
        unfold A
        rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
        have h₁ : (1 : ℝ) ≤ ((i+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
        have h₂ : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
        have hden : (1 : ℝ) ≤ ((i+1 : ℕ) : ℝ)^a*(j.factorial : ℝ) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) h₂
        exact (div_le_one (zero_lt_one.trans_le hden)).2 ((hf _).trans hden)
      refine (mul_le_of_le_one_left (norm_nonneg _) hfactor).trans ?_
      exact norm_log_power_error p (i+1) N j (Nat.succ_pos i) (Finset.mem_range.1 hi)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

/-- The exact summation cost for the computed, rounded logarithms. -/
theorem finite_head_error (N p m J j : ℕ) (hm : Nat.Prime (4*m+1)) :
    ‖standardCoefficient N p m J j-prefixCoefficient ((character m hm) ·) (anchor J) N j‖ ≤
      (N : ℝ)*(j : ℝ)*(N : ℝ)^j/(4*(2 : ℝ)^p) := by
  rw [standardCoefficient_eq _ _ _ _ _ hm]
  exact finite_head_error_of_norm_le_one ((character m hm) ·) (fun i => (character m hm).norm_le_one i)
    N p (anchor J) j

/-- Read the primitive-recursive evaluator whose precision and cutoff are
computed from the requested dyadic accuracy. -/
noncomputable def computedCoefficient (m J s j : ℕ) : ℂ :=
  readGaussian (ConciseIPRA.PTm.app scheduledCoefficientF
    ![var 0,var 1,var 2,var 3]) ![m,J,s,j]

theorem computedCoefficient_error (m J s j : ℕ) (hm : Nat.Prime (4*m+1)) :
    ‖computedCoefficient m J s j-
      FiniteCauchyApproximation.coefficient (character m hm).LFunction (anchor J : ℂ) (outerRadius J) j‖ ≤
        1/(2 : ℝ)^s := by
  let e : Fin 4 → ℕ := ![m,J,s,j]
  let N₀ : PTm 4 := cutoff (var 0) (var 1) (var 2)
  let p₀ : PTm 4 := logStage N₀ (var 3) (var 2)
  let N := prefixCutoff (4*m+1) J (s+1)
  let p := termValue p₀ e
  have hN : termValue N₀ e = N := by
    dsimp only [N₀]
    rw [cutoff,eval_mul,QuarticCharacterReading.eval_qchP,eval_mul,eval_add,eval_anchor,eval_pw,
      eval_two,eval_succ]
    rfl
  have hcost : 2^s*(N*j*N^j) ≤ 2^p := by
    have h := (holds_le _ _ e).1 (naturalTerms_sound
      (log_stage_budget (Γ := []) N₀ (var 3) (var 2)) e (by simp))
    rw [logCost,eval_mul,eval_mul,eval_mul,eval_pw,eval_pw,eval_pw,eval_two,hN] at h
    exact h
  have hcost' : (2 : ℝ)^s*((N : ℝ)*(j : ℝ)*(N : ℝ)^j) ≤ (2 : ℝ)^p := by exact_mod_cast hcost
  have hread : computedCoefficient m J s j = standardCoefficient N p m J j := by
    unfold computedCoefficient
    rw [readGaussian_congr e (scheduled_coefficient_at (var 0) (var 1) (var 2) (var 3))]
    change readGaussian (QuarticTaylorCoefficientProgram.coefficient N₀ p₀ (var 0)
      (QuarticTaylorCoefficientProgram.anchor (var 1)) (var 3)) e = _
    rw [read_coefficient _ _ _ _ _ e (show Nat.Prime (4*termValue (var 0) e+1) from hm),
      eval_anchor, hN, standardCoefficient_eq _ _ _ _ _ hm]
    rfl
  have hfinite : ‖computedCoefficient m J s j-prefixCoefficient ((character m hm) ·) (anchor J) N j‖ ≤
      1/(2 : ℝ)^(s+1) := by
    rw [hread]
    refine (finite_head_error N p m J j hm).trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [_root_.one_mul,pow_succ,show (N : ℝ)*(j : ℝ)*(N : ℝ)^j*(2^s*2) =
      2*(2^s*((N : ℝ)*(j : ℝ)*(N : ℝ)^j)) by ring]
    exact (mul_le_mul_of_nonneg_left hcost' (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have htail := coefficient_error_dyadic m J (s+1) j hm
  rw [norm_sub_rev] at htail
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((_root_.add_le_add hfinite htail).trans_eq ?_)
  rw [pow_succ]
  field_simp
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorCoefficientError
