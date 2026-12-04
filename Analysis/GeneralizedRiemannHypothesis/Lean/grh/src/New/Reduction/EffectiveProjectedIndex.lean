import New.Reduction.ProjectedIndexArithmetic
import New.Reduction.ProjectedIndexBudget
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An arithmetic upper certificate for the original projected index

The bit length of the integral scale replaces the real logarithm in an
upper exponent. The original level exponent and the loss support are
used exactly. The source loss estimate pays the resulting increase.
-/

noncomputable section

namespace New.Data

open Finset Module Real

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {P : Parameters} (D : Data P)

/-- The common numerator for the arithmetic cap at exceptional primes. -/
def effectiveIndexNumerator : ℕ :=
  D.f * D.a * finrank ℂ D.SourceForm * (Nat.log 2 D.natB + 1) ^ 2

/-- The arithmetic exponent cap for a prime in the index support. -/
def effectiveIndexExponent (p : ℕ) : ℕ :=
  if p = D.N then D.m * D.f * D.natB * finrank ℂ D.SourceForm else D.effectiveIndexNumerator / p

/-- The arithmetic natural product of the prime-power bounds. -/
def effectiveIndexProduct : ℕ :=
  ∏ p ∈ D.indexCertificatePrimes, p ^ D.effectiveIndexExponent p

private theorem bitLength_bounds :
    D.logB ≤ (Nat.log 2 D.natB : ℝ) + 1 ∧
      (Nat.log 2 D.natB : ℝ) + 1 ≤ 3 * D.logB := by
  have bPos : (0 : ℝ) < D.natB := by rw [D.cast_natB]; exact exp_pos _
  have bNe : D.natB ≠ 0 := (Nat.cast_pos.1 bPos).ne'
  have hHi : (D.natB : ℝ) ≤ 2 ^ (Nat.log 2 D.natB + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) D.natB).le
  have hLo : (2 : ℝ) ^ Nat.log 2 D.natB ≤ D.natB := by
    exact_mod_cast Nat.pow_log_le_self 2 bNe
  have hLower := Real.log_le_log bPos hHi
  have hUpper := Real.log_le_log (by positivity) hLo
  rw [← D.exp_logB, Real.log_exp, Real.log_pow, Nat.cast_add, Nat.cast_one] at hLower
  rw [← D.exp_logB, Real.log_exp, Real.log_pow] at hUpper
  have hTwoLt : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hTwoGt : 1 / 2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hOne : (1 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  exact ⟨hLower.trans (mul_le_of_le_one_right (by positivity) hTwoLt), by
    linarith only [hUpper, hOne, mul_le_mul_of_nonneg_left hTwoGt
      (Nat.cast_nonneg (Nat.log 2 D.natB))]⟩

/-- The arithmetic exponent dominates the literal source half-loss floor. -/
theorem projectedIndexExponent_le_effective {p : ℕ} (hp : p ∈ D.indexCertificatePrimes) :
    D.projectedIndexExponent p ≤ D.effectiveIndexExponent p := by
  by_cases hN : p = D.N
  · rw [hN, D.projectedIndexExponent_at_level, effectiveIndexExponent, ite_eq_left rfl]
  · rw [D.projectedIndexExponent_at_exceptional hN hp, effectiveIndexExponent, ite_eq_right hN]
    apply Nat.div_le_div_right
    apply Nat.floor_le_of_le
    have hLog : log D.natB = D.logB := by rw [← D.exp_logB, Real.log_exp]
    simp only [hLog, effectiveIndexNumerator, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (HasLogBound.pos D).le D.bitLength_bounds.1 _) (by positivity)

private theorem effectiveIndexExponent_le_nine_halfLoss {p : ℕ} (hp : p ∈ D.indexCertificatePrimes) :
    (D.effectiveIndexExponent p : ℝ) ≤ 9 * ((D.allowedLoss p / 2) * finrank ℂ D.SourceForm) := by
  have hLoss := D.allowedLoss_nonneg p
  by_cases hN : p = D.N
  · subst p
    rw [effectiveIndexExponent, ite_eq_left rfl, ← D.projectedIndexExponent_at_level, projectedIndexExponent]
    have hNonneg : 0 ≤ (D.allowedLoss D.N / 2) * finrank ℂ D.SourceForm := by positivity
    exact (Nat.floor_le hNonneg).trans (by linarith only [hNonneg])
  · rw [effectiveIndexExponent, ite_eq_right hN, D.halfLoss_at_exceptional hN hp, ← mul_div_assoc]
    refine Nat.cast_div_le.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hLog : log D.natB = D.logB := by rw [← D.exp_logB, Real.log_exp]
    simp only [hLog, effectiveIndexNumerator, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    calc (D.f : ℝ) * D.a * finrank ℂ D.SourceForm * ((Nat.log 2 D.natB : ℝ) + 1)^2
        ≤ _ * (3 * D.logB)^2 := by gcongr; exact (D.bitLength_bounds).2
      _ = _ := by ring

private theorem prime_of_index_support {p : ℕ} (hp : p ∈ D.indexCertificatePrimes) : p.Prime := by
  rcases D.mem_indexCertificatePrimes_iff_bounded.1 hp with hN | h
  · exact hN ▸ D.N_prime
  · exact h.1

/-- The computed upper product fits the original error unit per
ramified source dimension. -/
theorem log_effectiveIndexProduct_le :
    log D.effectiveIndexProduct ≤ finrank ℂ D.ramifiedSourceForms * D.errorUnit := by
  unfold effectiveIndexProduct
  push_cast
  rw [Real.log_prod (fun p hp ↦ pow_ne_zero _ (by exact_mod_cast (D.prime_of_index_support hp).ne_zero))]
  simp_rw [Real.log_pow]
  have hDim : (finrank ℂ D.SourceForm : ℝ) ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
    exact_mod_cast D.finrank_sourceForm_le_two_mul
  calc ∑ p ∈ D.indexCertificatePrimes, (D.effectiveIndexExponent p : ℝ) * log p
      ≤ ∑ p ∈ D.indexCertificatePrimes,
          (finrank ℂ D.ramifiedSourceForms * (9 * D.allowedLoss p)) * log p := by
        apply sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg p)
        have hBound := D.effectiveIndexExponent_le_nine_halfLoss hp
        have hCost := mul_le_mul_of_nonneg_right hDim (D.allowedLoss_nonneg p)
        linarith only [hBound, hCost]
    _ = finrank ℂ D.ramifiedSourceForms * (9 *
          ∑ p ∈ D.indexCertificatePrimes, D.allowedLoss p * log p) := by
        rw [mul_sum, mul_sum]
        simp only [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (D.nine_mul_sum_allowedLoss_mul_log_le D.indexCertificatePrimes) (Nat.cast_nonneg _)

private theorem projectedIndexProduct_pos : 0 < D.projectedIndexProduct := by
  unfold projectedIndexProduct
  exact prod_pos fun _ hp ↦ pow_pos (D.prime_of_index_support hp).pos _

private theorem projectedIndexProduct_le_effective : D.projectedIndexProduct ≤ D.effectiveIndexProduct := by
  unfold projectedIndexProduct effectiveIndexProduct
  exact prod_le_prod fun _ hp ↦ Nat.pow_le_pow_right
    (D.prime_of_index_support hp).pos (D.projectedIndexExponent_le_effective hp)

/-- The arithmetic product for all translates fits the original total
index budget. -/
theorem log_effectiveIndexProduct_pow_le (t : Finset D.chosenGL) :
    log ((D.effectiveIndexProduct ^ #t : ℕ) : ℝ) ≤
      #t * (finrank ℂ D.ramifiedSourceForms * D.errorUnit) := by
  rw [Nat.cast_pow, Real.log_pow]
  exact mul_le_mul_of_nonneg_left D.log_effectiveIndexProduct_le (Nat.cast_nonneg _)

/-- The full family of projected integral forms has the original
index bound at the arithmetic product raised to the translate count. -/
theorem indexLe_projectedPoincare_effective (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i, ∃ s ∈ t, y i ∈ D.projectedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (log ((D.effectiveIndexProduct ^ #t : ℕ) : ℝ)) D.gainExponent := by
  apply (D.indexLe_projectedPoincare_many_prime_product t hy).mono
  apply Real.log_le_log
  · exact_mod_cast pow_pos D.projectedIndexProduct_pos #t
  · exact_mod_cast Nat.pow_le_pow_left D.projectedIndexProduct_le_effective #t

end New.Data

end
