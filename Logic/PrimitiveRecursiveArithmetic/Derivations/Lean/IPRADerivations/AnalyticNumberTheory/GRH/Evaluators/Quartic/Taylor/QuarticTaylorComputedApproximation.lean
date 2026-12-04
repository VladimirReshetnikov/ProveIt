import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientError

/-!
# A simultaneous polynomial approximation from computed coefficients

The same requested precision covers every retained coefficient. The
polynomial uses the actual outputs of the primitive-recursive evaluator,
interpreted as Gaussian rationals.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorComputedApproximation

open Metric Polynomial
open FiniteCauchyApproximation
open QuarticTaylorApproximation
open QuarticTaylorCoefficientError (computedCoefficient computedCoefficient_error)
open QuarticCharacterReading (character)
open ComplexQuarticTableReading (character_ne_principal)
open scoped BigOperators

/-- One coefficient precision pays for the entire finite polynomial. -/
def coefficientPrecision (q J k : ℕ) : ℕ :=
  let N := terms q J k
  k+1+(Nat.log 2 ((N+1)*(anchor J+1)^N)).succ

/-- The shifted polynomial whose coefficients are read from the compiled program. -/
noncomputable def computedApproximant (m J k : ℕ) : Polynomial ℂ :=
  shifted (computedCoefficient m J (coefficientPrecision (4*m+1) J k))
    (anchor J : ℂ) (terms (4*m+1) J k)

theorem coefficient_payment (q J k : ℕ) :
    let N := terms q J k
    (N : ℝ)*((anchor J : ℝ)+1)^N/(2 : ℝ)^(coefficientPrecision q J k) ≤
      (1/2 : ℝ)^k/2 := by
  let N := terms q J k
  let B : ℝ := (anchor J : ℝ)+1
  let l := (Nat.log 2 ((N+1)*(anchor J+1)^N)).succ
  have h : (N+1)*(anchor J+1)^N ≤ 2^l :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) ((N+1)*(anchor J+1)^N)).le
  have hl : ((N : ℝ)+1)*B^N ≤ (2 : ℝ)^l := by
    have h' := Nat.cast_le (α := ℝ).2 h
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,B] using h'
  have hN : (N : ℝ)*B^N ≤ (2 : ℝ)^l := by
    have hB : 0 ≤ B := add_nonneg (Nat.cast_nonneg _) zero_le_one
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hB _)).trans hl
  change (N : ℝ)*B^N/(2 : ℝ)^(k+1+l) ≤ _
  have heq : (1/2 : ℝ)^k/2 = 1/(2 : ℝ)^(k+1) := by
    simp only [div_eq_mul_inv,_root_.one_mul,inv_pow,pow_succ,mul_inv_rev,_root_.mul_comm]
  rw [heq,pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [_root_.one_mul]
  calc
    _ ≤ (2 : ℝ)^l*2^(k+1) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by ring

theorem computedApproximant_degree_le (m J k : ℕ) :
    (computedApproximant m J k).natDegree ≤ terms (4*m+1) J k :=
  shifted_degree_le _ _ _

/-- The degree-capped polynomial built from computed coefficients pays
the actual value error on the report's full inner disk. -/
theorem approximant_error_of_entire_coefficients (q J k : ℕ) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hM : ∀ w ∈ sphere (anchor J : ℂ) (outerRadius J),
      ‖F w‖ ≤ (magnitude q J : ℝ)) (f : ℕ → ℂ)
    (hcoeff : ∀ j, ‖f j - coefficient F (anchor J : ℂ) (outerRadius J) j‖ ≤
      1/(2 : ℝ)^(coefficientPrecision q J k)) {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖(shifted f (anchor J : ℂ) (terms q J k)).eval z-F z‖ ≤ (1/2 : ℝ)^k := by
  let N := terms q J k
  let B : ℝ := (anchor J : ℝ)+1
  let s := coefficientPrecision q J k
  let co := coefficient F (anchor J : ℂ) (outerRadius J)
  let P := shifted co (anchor J : ℂ) N
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) (anchor J)]
  have hzB : ‖z-(anchor J : ℂ)‖ ≤ B := hz.trans (by unfold innerRadius B; linarith only)
  have hcoef : ‖(shifted f (anchor J : ℂ) N).eval z-P.eval z‖ ≤ (1/2 : ℝ)^k/2 := by
    refine LE.le.trans ?_ (coefficient_payment q J k)
    change ‖(shifted f (anchor J : ℂ) N).eval z-P.eval z‖ ≤ _
    rw [eval_shifted,show P = shifted co (anchor J : ℂ) N from rfl,eval_shifted,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range N, (1/(2 : ℝ)^s)*B^N := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← sub_mul,norm_mul,norm_pow]
        exact mul_le_mul (hcoeff j)
          ((pow_le_pow_left₀ (norm_nonneg _) hzB _).trans
            (pow_le_pow_right₀ hB (Finset.mem_range.1 hj).le)) (by positivity) (by positivity)
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  have htail : ‖P.eval z-F z‖ ≤ (1/2 : ℝ)^k/2 := by
    rw [norm_sub_rev]
    have hr := radius_facts J
    exact (shifted_cauchy_error F (anchor J : ℂ) hr.1 hr.2.1 hF.differentiableOn hM N hz).trans
      (CauchyDegreeBudget.tail_le_half_precision (magnitude q J) (128*anchor J) k
        (by unfold anchor; positivity) (div_nonneg hr.1 (hr.1.trans_lt hr.2.1).le) (relative_gap J))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((_root_.add_le_add hcoef htail).trans_eq (add_halves _))


/-- The degree-capped polynomial built from computed coefficients pays
the actual value error on the report's full inner disk. -/
theorem approximant_error_of_coefficients {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J k : ℕ) (f : ℕ → ℂ)
    (hcoeff : ∀ j, ‖f j - coefficient χ.LFunction (anchor J : ℂ) (outerRadius J) j‖ ≤
      1/(2 : ℝ)^(coefficientPrecision q J k)) {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖(shifted f (anchor J : ℂ) (terms q J k)).eval z-χ.LFunction z‖ ≤ (1/2 : ℝ)^k := by
  refine approximant_error_of_entire_coefficients q J k (DirichletCharacter.differentiable_LFunction hχ)
    ?_ f hcoeff hz
  intro w hw
  exact norm_on_outer_disk χ hχ J (mem_closedBall.2 (mem_sphere.1 hw).le)

/-- The published quartic approximation uses exactly the original
computed coefficient table and degree budget. -/
theorem computedApproximant_error (m J k : ℕ) (hm : Nat.Prime (4*m+1)) {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖(computedApproximant m J k).eval z-(character m hm).LFunction z‖ ≤ (1/2 : ℝ)^k := by
  letI : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  exact approximant_error_of_coefficients (character m hm) (character_ne_principal m hm) J k
    (computedCoefficient m J (coefficientPrecision (4*m+1) J k))
    (fun j => computedCoefficient_error m J _ j hm) hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorComputedApproximation
