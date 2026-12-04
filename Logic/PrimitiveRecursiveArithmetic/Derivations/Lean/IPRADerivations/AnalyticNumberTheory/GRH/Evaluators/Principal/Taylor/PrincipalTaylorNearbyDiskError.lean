import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorDiskError

/-! The prescribed principal coefficient and split clocks have
additional precision on the original counted chart's smaller disk. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorNearbyDiskError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (eval_succ holds_le)
open StandardGaussian (readRational)
open StandardGaussianFiniteFolds (bufferPolynomial)
open DirichletCharacter Polynomial Metric FiniteCauchyApproximation
open QuarticTaylorApproximation (anchor anchor_ge outerRadius terms magnitude)
open QuarticTaylorComputedApproximation (coefficientPrecision coefficient_payment)
open PrincipalTaylorComputedApproximation (computedApproximant)
open PrincipalApproximantBounds (norm_principal_outer_disk)
open PrincipalTaylorDiskError (source_eval leading_l1_bound split_schedule_payment)
open PrincipalTaylorSplit (source source_length read_flag reportPolynomial reportPolynomial_eval)
open QuadraticTaylorSplit (horizon splitStage)

noncomputable def nearbyRadius (J : ℕ) : ℝ := (anchor J : ℝ)-1/16

private theorem nearby_radius_one (J : ℕ) : 1 ≤ nearbyRadius J := by
  unfold nearbyRadius
  linarith only [anchor_ge J]

private theorem half_degree_le (q J k : ℕ) :
    CauchyDegreeBudget.terms (magnitude q J) (64*anchor J) (2*k) ≤ terms q J k := by
  let M := magnitude q J
  let ν := 64*anchor J
  have e : 128*anchor J = 2*ν := by dsimp [ν]; ring
  have l : (Nat.log 2 (2*M*ν)).succ ≤ (Nat.log 2 (2*M*(2*ν))).succ :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.mul_le_mul_left _ (by omega)))
  unfold terms CauchyDegreeBudget.terms
  rw [e]
  change ν * (2 * k + (Nat.log 2 (2 * M * ν)).succ) ≤
    2 * ν * (k + (Nat.log 2 (2 * M * (2 * ν))).succ)
  calc
    _ ≤ ν * (2 * (k + (Nat.log 2 (2 * M * (2 * ν))).succ)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

private theorem reserve_gap (J : ℕ) (D : ℝ) (hD : 1 ≤ D) (hs : nearbyRadius J+1/32 ≤ D)
    (hA : D ≤ (anchor J : ℝ)+1) :
    1/((64*anchor J : ℕ) : ℝ) ≤ 1-nearbyRadius J/D := by
  have ha := anchor_ge J
  have hd : 0 < D := by linarith
  have h2 : D ≤ (2 : ℝ)*(anchor J : ℝ) := by linarith
  have same : 1-nearbyRadius J/D = (D-nearbyRadius J)/D := by
    rw [sub_div, div_self hd.ne']
  have hv : (0 : ℝ) < ((64*anchor J : ℕ) : ℝ) := by
    push_cast
    positivity
  rw [same, div_le_div_iff₀ hv hd]
  push_cast
  nlinarith only [h2, mul_nonneg (show 0 ≤ 64*(anchor J : ℝ) by positivity)
    (show 0 ≤ D-nearbyRadius J-1/32 by linarith)]

private theorem radius_power (q J k : ℕ) :
    nearbyRadius J ^ terms q J k ≤
      (1/2 : ℝ)^k*((anchor J : ℝ)+1)^terms q J k := by
  let N := terms q J k
  let R : ℝ := (anchor J : ℝ)+1
  let r := nearbyRadius J
  let ρ := r/R
  let ν := 64*anchor J
  have hAr : (1024 : ℝ) ≤ (anchor J : ℝ) := anchor_ge J
  have hR : 0 < R := by dsimp [R]; positivity
  have hν : 0 < ν := by
    have ha : 0 < anchor J := by exact_mod_cast (show (0 : ℝ) < (anchor J : ℝ) by linarith)
    exact Nat.mul_pos (by decide) ha
  have hρ : 0 ≤ ρ := div_nonneg (zero_le_one.trans (nearby_radius_one J)) hR.le
  have hρ1 : ρ ≤ 1 := (div_le_one hR).2 (by dsimp [r, R, nearbyRadius]; linarith)
  have gap := reserve_gap J R (by dsimp [R]; linarith) (by dsimp [R,nearbyRadius]; linarith) le_rfl
  have half := CauchyDegreeBudget.pow_block_le_half hν hρ gap
  have index : ν*k ≤ N := by
    unfold N terms CauchyDegreeBudget.terms ν
    have e : 128*anchor J = (64*anchor J)*2 := by ring
    rw [e, Nat.mul_assoc (64*anchor J) 2]
    exact Nat.mul_le_mul_left (64*anchor J) (by omega)
  have hp : ρ^N ≤ (1/2 : ℝ)^k := calc
    _ ≤ ρ^(ν*k) := pow_le_pow_of_le_one hρ hρ1 index
    _ = (ρ^ν)^k := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hρ _) half _
  calc
    r^N = ρ^N*R^N := by rw [← mul_pow]; congr 1; dsimp [ρ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (pow_nonneg hR.le N)

/-- The same prescribed principal coefficient table has twice its
usual value precision on the full counted chart disk. -/
theorem computed_error (q J k : ℕ) [NeZero q] {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ nearbyRadius J) :
    ‖(computedApproximant q J k).eval z-LFunctionTrivChar₁ q z‖ ≤ (1/2 : ℝ)^(2*k) := by
  let A := anchor J
  let R := outerRadius J
  let r := nearbyRadius J
  let M := magnitude q J
  let N := terms q J k
  let s := coefficientPrecision q J k
  let ν := 64*A
  let F := LFunctionTrivChar₁ q
  let co := coefficient F (A : ℂ) R
  let P := shifted co (A : ℂ) N
  have he := anchor_ge J
  have hR : 1 ≤ R := by dsimp [R,outerRadius]; linarith
  have hr : 1 ≤ r := nearby_radius_one J
  have hrR : r < R := by dsimp [r,R,nearbyRadius,outerRadius]; linarith
  have hν : 0 < ν := by
    have ha : 0 < A := by exact_mod_cast (show (0 : ℝ) < (anchor J : ℝ) by linarith)
    exact Nat.mul_pos (by decide) ha
  have htail : ‖P.eval z-F z‖ ≤ (1/2 : ℝ)^(2*k)/2 := by
    rw [norm_sub_rev]
    have hM : ∀ w ∈ sphere (A : ℂ) R, ‖F w‖ ≤ (M : ℝ) :=
      fun w hw => norm_principal_outer_disk q J (mem_closedBall.2 (mem_sphere.1 hw).le)
    have ht := shifted_cauchy_error F (A : ℂ) (zero_le_one.trans hr) hrR
      (differentiable_LFunctionTrivChar₁ q).differentiableOn hM N hz
    let ρ := r/R
    have hρ : 0 ≤ ρ := div_nonneg (zero_le_one.trans hr) (zero_le_one.trans hR)
    have hρ1 : ρ < 1 := (div_lt_one (zero_lt_one.trans_le hR)).2 hrR
    have hgap := reserve_gap J R hR (by dsimp [R,r,nearbyRadius,outerRadius]; linarith)
      (by dsimp [R,outerRadius]; linarith)
    have pay := CauchyDegreeBudget.tail_le_half_precision M ν (2*k) hν hρ hgap
    refine ht.trans ?_
    refine _root_.le_trans ?_ pay
    apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ 1-ρ)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ hρ1.le (half_degree_le q J k)) (Nat.cast_nonneg _)
  have hcoef : ‖(computedApproximant q J k).eval z-P.eval z‖ ≤ (1/2 : ℝ)^(2*k)/2 := by
    refine _root_.le_trans (b := (N : ℝ)*r^N/(2 : ℝ)^s) ?_ ?_
    · change ‖(shifted _ _ N).eval z-(shifted co (A : ℂ) N).eval z‖ ≤ (N : ℝ)*r^N/(2 : ℝ)^s
      rw [eval_shifted,eval_shifted,← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j ∈ Finset.range N, (1/(2 : ℝ)^s)*r^N := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← sub_mul,norm_mul,norm_pow]
          exact _root_.mul_le_mul
            (PrincipalTaylorCoefficientError.computedCoefficient_error q J s j)
            ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans
              (pow_le_pow_right₀ hr (Finset.mem_range.1 hj).le)) (by positivity) (by positivity)
        _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
    · calc
        (N : ℝ)*r^N/(2 : ℝ)^s ≤ (1/2 : ℝ)^k*((N : ℝ)*((A : ℝ)+1)^N/(2 : ℝ)^s) := by
          rw [← mul_div_assoc, _root_.mul_left_comm ((1/2 : ℝ)^k)]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (radius_power q J k) (Nat.cast_nonneg _)) (by positivity)
        _ ≤ (1/2 : ℝ)^k*((1/2 : ℝ)^k/2) :=
          mul_le_mul_of_nonneg_left (coefficient_payment q J k) (by positivity)
        _ = _ := by rw [two_mul,pow_add]; ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((_root_.add_le_add hcoef htail).trans_eq (by ring))

variable {n : ℕ}

private theorem holds_equal_one (p : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (p ≐ one) e ↔ termValue p e = 1 := Iff.rfl

/-- Read the actual returned split at the original stage on the
counted chart disk with the stronger combined error. -/
theorem report_error (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 2 ≤ termValue k e)
    {z : ℂ} (hz : ‖z-(anchor (termValue J e) : ℂ)‖ ≤ nearbyRadius (termValue J e)) :
    letI : NeZero (termValue q e) := ⟨hq.ne'⟩
    ‖(reportPolynomial q J k e).eval z-LFunctionTrivChar₁ (termValue q e) z‖ ≤
      (1/2 : ℝ)^(2*termValue k e+1) := by
  letI : NeZero (termValue q e) := ⟨hq.ne'⟩
  let Q := termValue q e
  let J' := termValue J e
  let k' := termValue k e
  let K := k'+1
  let S := source q J (succ k)
  let B := horizon q J (succ k)
  let T := splitStage q J k
  let N := terms Q J' K
  let r := nearbyRadius J'
  let D : ℝ := (anchor J' : ℝ)+1
  let ℓ := readRational (GaussianRationalL1.qL1 (GaussianTaylorSplitCore.lead S B)) e
  have hs := (holds_equal_one (GaussianTaylorSplitCore.status S B) e).2 (read_flag q J k e hq hk)
  have hlen : termValue (succ B) e = N := by
    have hl := (StandardArithmetic.eval_eq e (source_length (Γ := []) q J (succ k))).symm.trans
      (StandardArithmetic.eval_eq e (PrincipalTaylorScheduledTable.scheduled_length (Γ := []) q J (succ k)))
    rw [QuarticTaylorBudgets.read_termCountFor, eval_succ] at hl
    exact hl
  have hdeg : termValue (succ (GaussianTaylorSplitCore.degree S B)) e ≤ N := by
    have hd := (holds_le _ _ e).1 (naturalTerms_sound
      (GaussianRationalPolynomialDegree.degree_le (Γ := []) S B) e (by simp))
    rw [← hlen, eval_succ, eval_succ]
    exact Nat.succ_le_succ hd
  have hℓ₀ : 0 ≤ ℓ := by
    dsimp only [ℓ]
    rw [StandardGaussianCoefficientError.read_qL1]
    positivity
  have hbound := split_schedule_payment q J k e ℓ (leading_l1_bound q J (succ k) e hq hs)
  have hr : 1 ≤ r := nearby_radius_one J'
  have hdiv : 0 ≤ ℓ/(2 : ℝ)^(termValue T e) :=
    div_nonneg hℓ₀ (pow_nonneg (by norm_num) _)
  have pay : ℓ/(2 : ℝ)^(termValue T e)*r^(termValue (succ (GaussianTaylorSplitCore.degree S B)) e) ≤
      (1/2 : ℝ)^(2*K) := calc
    _ ≤ ℓ/(2 : ℝ)^(termValue T e)*r^N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hdeg) hdiv
    _ ≤ ℓ/(2 : ℝ)^(termValue T e)*((1/2 : ℝ)^K * D^N) :=
      mul_le_mul_of_nonneg_left (radius_power Q J' K) hdiv
    _ = (1/2 : ℝ)^K*(ℓ/(2 : ℝ)^(termValue T e)*D^N) := by ring
    _ ≤ (1/2 : ℝ)^K*(1/2 : ℝ)^K :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := (pow_add (1/2 : ℝ) K K).symm.trans (by rw [two_mul])
  have he := GaussianTaylorSplitCoreReading.buffer_error S B T e
    (source_length q J (succ k)) hs hr hz (by positivity) pay
  rw [source_eval,sub_add_cancel,eval_succ] at he
  rw [reportPolynomial_eval q J k e z hq hk]
  have hc := computed_error Q J' K hz
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((computedApproximant Q J' K).eval z) _).trans ?_
  refine (_root_.add_le_add he hc).trans_eq ?_
  change (1/2 : ℝ)^(2*(k'+1))+(1/2 : ℝ)^(2*(k'+1)) = (1/2 : ℝ)^(2*k'+1)
  have hx : 2*(k'+1) = (2*k'+1)+1 := by omega
  rw [hx,pow_succ]
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorNearbyDiskError
