import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerCorrectionUnitSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.InflatedReportBoxMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianCoefficientError

/-!
# Standard reading of the sampled Euler correction

The actual masked Gaussian fold reads as a product over the distinct
prime divisors of its modulus. Local observation errors then give a
bound on the difference from the analytic changed-level correction.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianEulerCorrectionReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_of_prime prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic
open StandardEuclideanReading (eval_eqb)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral read_product read_eq_of_value_eq)
open StandardGaussianCoefficientError (read_qsub read_rationalLE_iff)
open QuadraticRightBoxGrid (normSquare read_normSquare read_normalize)
open StandardGaussian (readInteger_nat)
open GaussianRationalMetric (bounded squaredTolerance)
open GaussianEulerCorrectionUnitSamples
  (unitSample unit_sample_of_bound unitSamples unit_samples_at unitCorrection)
open ComplexPhaseReading (read_qone)
open GaussianEulerCorrection
open InflatedReportBoxMargin (levelFactors regularizedFactor regularizedFactor_changeLevel)
open scoped BigOperators

variable {n : ℕ}

theorem read_mask (Q p : PTm n) (a : Fin n → ℕ) :
    termValue (inst2 eB p Q) a = 1 ↔ Nat.Prime (termValue p a) ∧ termValue p a ∣ termValue Q a := by
  rw [inst2_e, eval_mul]
  constructor
  · intro h
    have hp := Nat.eq_one_of_mul_eq_one_right h
    have hd := Nat.eq_one_of_mul_eq_one_left h
    have hb : naturalTerms.Holds (isP p ≐ one) a := hp
    have prime := prime_of_holds_prime p a
      (naturalTerms_sound (prime_of_isP (Γ := [isP p ≐ one]) Prf.hyp0) a (by simpa using hb))
    rw [eval_eqb, eval_rem _ _ _ prime.pos, eval_zero] at hd
    exact ⟨prime, Nat.dvd_of_mod_eq_zero (by split at hd <;> simp_all)⟩
  · rintro ⟨hp, hd⟩
    have test := eval_eq_single a (holds_prime_of_prime p a hp)
      (isP_of_prime (Γ := [Primes.prime p]) Prf.hyp0)
    rw [test, eval_eqb, eval_rem _ _ _ hp.pos, eval_zero, Nat.mod_eq_zero_of_dvd hd]
    rfl

theorem read_factor (Q p z : PTm n) (a : Fin n → ℕ) :
    readGaussian (factor Q p z) a =
      if Nat.Prime (termValue p a) ∧ termValue p a ∣ termValue Q a then 1 - readGaussian z a else 1 := by
  classical
  have hone : readGaussian (GaussianRationalReciprocal.qone : PTm n) a = 1 := read_qone a
  by_cases h : Nat.Prime (termValue p a) ∧ termValue p a ∣ termValue Q a
  · have bit := (read_mask Q p a).2 h
    have value := eval_eq_single a (A := inst2 eB p Q ≐ one) bit
      (factor_active (Γ := [inst2 eB p Q ≐ one]) Q p z Prf.hyp0)
    rw [if_pos h, read_eq_of_value_eq a value, read_qsub, hone]
  · have bit : termValue (inst2 eB p Q) a = 0 := by
      rcases naturalTerms_sound (mask_cases (Γ := []) Q p) a (by simp) with hz | ho
      · exact hz
      · exact (h ((read_mask Q p a).1 ho)).elim
    have value := eval_eq_single a (A := inst2 eB p Q ≐ zero) bit
      (factor_inactive (Γ := [inst2 eB p Q ≐ zero]) Q p z Prf.hyp0)
    rw [if_neg h, read_eq_of_value_eq a value, hone]

/-- The exact standard value of the computed fold, with no evaluation of
the local samples assumed. -/
theorem read_correction (Q Z : PTm n) (a : Fin n → ℕ) (hQ : 0 < termValue Q a) :
    readGaussian (correction Q Z) a =
      ∏ p ∈ (termValue Q a).primeFactors, (1 - readGaussian (entry Z (num p)) a) := by
  classical
  rw [correction, read_product, eval_succ]
  have factors :
      ((Finset.range (termValue Q a + 1)).filter (fun p => p.Prime ∧ p ∣ termValue Q a)) =
        (termValue Q a).primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
    exact ⟨fun ⟨_, hp, hd⟩ => ⟨hp, hd, hQ.ne'⟩,
      fun ⟨hp, hd, _⟩ => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hQ hd), hp, hd⟩⟩
  rw [← factors, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [readGaussian_congr a (factor_at Q Z (num p)), read_factor, eval_numeral]

private theorem bounded_products_error (S : Finset ℕ) (f g : ℕ → ℂ) (B : ℕ → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (hb : ∀ p ∈ S, 1 ≤ B p)
    (hf : ∀ p ∈ S, ‖f p‖ ≤ B p) (hg : ∀ p ∈ S, ‖g p‖ ≤ B p)
    (he : ∀ p ∈ S, ‖f p - g p‖ ≤ ε) :
    ‖(∏ p ∈ S, f p) - ∏ p ∈ S, g p‖ ≤ (S.card : ℝ) * ε * ∏ p ∈ S, B p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have below {j : ℕ} (hj : j ∈ S) : j ∈ insert p S := Finset.mem_insert_of_mem hj
    have tail := ih (fun _ hj => hb _ (below hj)) (fun _ hj => hf _ (below hj))
      (fun _ hj => hg _ (below hj)) (fun _ hj => he _ (below hj))
    have rightNorm : ‖∏ j ∈ S, g j‖ ≤ ∏ j ∈ S, B j := by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j hj => hg j (below hj))
    have rightNonneg : 0 ≤ ∏ j ∈ S, B j := (norm_nonneg _).trans rightNorm
    have here := Finset.mem_insert_self p S
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.prod_insert hp, Finset.card_insert_of_notMem hp,
      Nat.cast_add, Nat.cast_one]
    calc
      _ = ‖f p * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j) + (f p - g p) * ∏ j ∈ S, g j‖ := by
        congr 1
        ring
      _ ≤ ‖f p‖ * ‖(∏ j ∈ S, f j) - ∏ j ∈ S, g j‖ + ‖f p - g p‖ * ‖∏ j ∈ S, g j‖ := by
        simpa only [norm_mul] using norm_add_le
          (f p * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j)) ((f p - g p) * ∏ j ∈ S, g j)
      _ ≤ B p * ((S.card : ℝ) * ε * ∏ j ∈ S, B j) + ε * ∏ j ∈ S, B j :=
        _root_.add_le_add (mul_le_mul (hf p here) tail (norm_nonneg _) (_root_.le_trans zero_le_one (hb p here)))
          (mul_le_mul (he p here) rightNorm (norm_nonneg _) hε)
      _ ≤ _ := by
        have cap : ε * (∏ j ∈ S, B j) ≤ B p * (ε * ∏ j ∈ S, B j) := by
          simpa only [_root_.one_mul] using
            mul_le_mul_of_nonneg_right (hb p here) (mul_nonneg hε rightNonneg)
        linarith only [cap]

private theorem local_dirichlet_norm {q p : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : Nat.Prime p) {z : ℂ} (hz : 0 < z.re) :
    ‖χ (p : ZMod q) * (p : ℂ)^(-z)‖ ≤ 1 := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpow : ‖(p : ℂ)^(-z)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp₀, Complex.neg_re]
    exact (Real.rpow_lt_one_of_one_lt_of_neg hp₁ (neg_lt_zero.2 hz)).le
  rw [norm_mul]
  simpa only [_root_.mul_one] using
    mul_le_mul (χ.norm_le_one (p : ZMod q)) hpow (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

/-- Local errors on the live input samples give an error for the actual
Euler product. The product of the prime radii is at most the modulus. -/
theorem correction_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Q Z : PTm n)
    (a : Fin n → ℕ) {z : ℂ} (hz : 0 < z.re) (hQ : 0 < termValue Q a)
    {ε : ℝ} (hε : 0 ≤ ε)
    (localBounds : ∀ p ∈ (termValue Q a).primeFactors, ‖readGaussian (entry Z (num p)) a‖ ≤ 1)
    (localErrors : ∀ p ∈ (termValue Q a).primeFactors,
      ‖readGaussian (entry Z (num p)) a - χ (p : ZMod q) * (p : ℂ)^(-z)‖ ≤ ε) :
    ‖readGaussian (correction Q Z) a - levelFactors (termValue Q a) χ z‖ ≤
      ((termValue Q a).primeFactors.card : ℝ) * ε * termValue Q a := by
  rw [read_correction Q Z a hQ, levelFactors]
  have hp (p : ℕ) (h : p ∈ (termValue Q a).primeFactors) := Nat.prime_of_mem_primeFactors h
  have primeRadius (p : ℕ) (h : p ∈ (termValue Q a).primeFactors) : (2 : ℝ) ≤ p := by
    exact_mod_cast (hp p h).two_le
  have bound := bounded_products_error (termValue Q a).primeFactors
    (fun p => 1 - readGaussian (entry Z (num p)) a) (fun p => 1 - χ (p : ZMod q) * (p : ℂ)^(-z))
    (fun p => (p : ℝ)) ε hε
    (fun p h => by exact_mod_cast (hp p h).one_lt.le)
    (fun p h => (norm_sub_le _ _).trans (by rw [norm_one]; linarith [localBounds p h, primeRadius p h]))
    (fun p h => (norm_sub_le _ _).trans (by
      rw [norm_one]
      linarith [local_dirichlet_norm χ (hp p h) hz, primeRadius p h]))
    (fun p h => by
      rw [show (1 - readGaussian (entry Z (num p)) a) - (1 - χ (p : ZMod q) * (p : ℂ)^(-z)) =
        χ (p : ZMod q) * (p : ℂ)^(-z) - readGaussian (entry Z (num p)) a by ring, norm_sub_rev]
      exact localErrors p h)
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) hε))
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hQ (Nat.prod_primeFactors_dvd _)

/-- This is the changed-level comparison with the exact original
regularized factors and the computed correction. -/
theorem regularized_change_level_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Q Z : PTm n) (a : Fin n → ℕ) [NeZero (termValue Q a)]
    (hqQ : q ∣ termValue Q a) {z : ℂ} (hz : 0 < z.re)
    {ε : ℝ} (hε : 0 ≤ ε)
    (localBounds : ∀ p ∈ (termValue Q a).primeFactors, ‖readGaussian (entry Z (num p)) a‖ ≤ 1)
    (localErrors : ∀ p ∈ (termValue Q a).primeFactors,
      ‖readGaussian (entry Z (num p)) a - χ (p : ZMod q) * (p : ℂ)^(-z)‖ ≤ ε) :
    ‖regularizedFactor (DirichletCharacter.changeLevel hqQ χ) z -
      regularizedFactor χ z * readGaussian (correction Q Z) a‖ ≤
        ‖regularizedFactor χ z‖ * (((termValue Q a).primeFactors.card : ℝ) * ε * termValue Q a) := by
  rw [regularizedFactor_changeLevel hqQ χ z, ← mul_sub, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left
    (correction_error χ Q Z a hz (Nat.pos_of_ne_zero (NeZero.ne _)) hε localBounds localErrors) (norm_nonneg _)

private theorem read_unit_sample_of_bound (x : PTm n) (a : Fin n → ℕ)
    (hx : ‖readGaussian x a‖ ≤ 1) : readGaussian (unitSample x) a = readGaussian x a := by
  have guard : naturalTerms.Holds (bounded x one one) a := by
    change naturalTerms.Holds (RationalArgmin.rationalLE (normSquare x) (squaredTolerance one one)) a
    rw [read_rationalLE_iff, read_normSquare, squaredTolerance,
      read_normalize _ _ _ (show 0 < termValue (one * one : PTm n) a from Nat.one_pos), readInteger_nat]
    have ev : termValue (one * one : PTm n) a = 1 := by rw [eval_mul]; rfl
    rw [ev]
    norm_num
    nlinarith only [hx, norm_nonneg (readGaussian x a)]
  exact read_eq_of_value_eq a (eval_eq_single a guard (unit_sample_of_bound x Prf.hyp0))

private theorem read_unit_samples_of_bound (Q Z : PTm n) (a : Fin n → ℕ) (p : ℕ)
    (hp : p ≤ termValue Q a) (hx : ‖readGaussian (entry Z (num p)) a‖ ≤ 1) :
    readGaussian (entry (unitSamples Q Z) (num p)) a = readGaussian (entry Z (num p)) a := by
  have guard := (holds_lt (num p) (succ Q) a).2 (by rw [eval_numeral, eval_succ]; exact Nat.lt_succ_of_le hp)
  exact (read_eq_of_value_eq a (eval_eq_single a guard (unit_samples_at Q Z (num p) Prf.hyp0))).trans
    (read_unit_sample_of_bound _ a hx)

private theorem local_dirichlet_norm_reserve {q p : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : Nat.Prime p) {z : ℂ} (hz : (1 / 8 : ℝ) ≤ z.re) :
    ‖χ (p : ZMod q) * (p : ℂ)^(-z)‖ ≤ 15 / 16 := by
  have two_le_p : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have two_power : (2 : ℝ)^(-(1 / 8) : ℝ) ≤ 15 / 16 := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by norm_num)
    calc
      ((2 : ℝ)^(-(1 / 8) : ℝ))^8 = (2 : ℝ)^(-1 : ℝ) := by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]; norm_num
  have power : ‖(p : ℂ)^(-z)‖ ≤ 15 / 16 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp₀, Complex.neg_re]
    exact ((Real.rpow_le_rpow_left_iff hp₁).2 (by linarith only [hz])).trans
      ((Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) two_le_p (by norm_num)).trans two_power)
  rw [norm_mul]
  simpa only [_root_.one_mul] using
    mul_le_mul (χ.norm_le_one (p : ZMod q)) power (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

/-- On the report's larger half-plane, one sixteenth of local error
preserves every selected observation under the unit-radius test. The
actual capped correction therefore satisfies the same regularized
change-of-level comparison with no separate local norm hypothesis. -/
theorem unit_regularized_change_level_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Q Z : PTm n) (a : Fin n → ℕ) [NeZero (termValue Q a)]
    (hqQ : q ∣ termValue Q a) {z : ℂ} (hz : (1 / 8 : ℝ) ≤ z.re)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 16)
    (localErrors : ∀ p ∈ (termValue Q a).primeFactors,
      ‖readGaussian (entry Z (num p)) a - χ (p : ZMod q) * (p : ℂ)^(-z)‖ ≤ ε) :
    ‖regularizedFactor (DirichletCharacter.changeLevel hqQ χ) z -
      regularizedFactor χ z * readGaussian (unitCorrection Q Z) a‖ ≤
        ‖regularizedFactor χ z‖ * (((termValue Q a).primeFactors.card : ℝ) * ε * termValue Q a) := by
  have bound (p : ℕ) (hp : p ∈ (termValue Q a).primeFactors) :
      ‖readGaussian (entry Z (num p)) a‖ ≤ 1 := by
    let obs := readGaussian (entry Z (num p)) a
    let exactValue := χ (p : ZMod q) * (p : ℂ)^(-z)
    calc
      ‖obs‖ = ‖(obs - exactValue) + exactValue‖ := by rw [sub_add_cancel]
      _ ≤ ‖obs - exactValue‖ + ‖exactValue‖ := norm_add_le _ _
      _ ≤ 1 := by
        dsimp only [obs, exactValue]
        linarith only [localErrors p hp, local_dirichlet_norm_reserve χ (Nat.prime_of_mem_primeFactors hp) hz, hsmall]
  have read (p : ℕ) (hp : p ∈ (termValue Q a).primeFactors) :
      readGaussian (entry (unitSamples Q Z) (num p)) a = readGaussian (entry Z (num p)) a :=
    read_unit_samples_of_bound Q Z a p
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.dvd_of_mem_primeFactors hp)) (bound p hp)
  exact regularized_change_level_error χ Q (unitSamples Q Z) a hqQ (by linarith only [hz]) hε
    (fun p hp => (read p hp).symm ▸ bound p hp)
    (fun p hp => (read p hp).symm ▸ localErrors p hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianEulerCorrectionReading
