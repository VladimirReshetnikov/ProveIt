import New.Reduction.ProjectedIndexEnvelope

/-!
# The original index budget for the finite prime product
-/

noncomputable section

namespace New.Data

open Finset Module Real

set_option autoImplicit false
set_option maxHeartbeats 640000

variable {P : Parameters} (D : Data P)

/-- The finite prime product fits the original bound per translate. -/
theorem log_projectedIndexProduct_le :
    log D.projectedIndexProduct ≤ finrank ℂ D.ramifiedSourceForms * D.errorUnit := by
  classical
  have hPrime : ∀ p ∈ D.indexCertificatePrimes, p.Prime := by
    intro p hp
    rcases mem_union.1 hp with hMem | hN
    · exact (mem_filter.1 (mem_filter.1 hMem).1).2.1
    · simpa only [mem_singleton.1 hN] using D.N_prime
  unfold projectedIndexProduct
  push_cast
  rw [Real.log_prod (fun p hp ↦ pow_ne_zero _ (by exact_mod_cast (hPrime p hp).ne_zero))]
  simp_rw [Real.log_pow]
  have hDim : (finrank ℂ D.SourceForm : ℝ) ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
    exact_mod_cast D.finrank_sourceForm_le_two_mul
  calc
    ∑ p ∈ D.indexCertificatePrimes, (D.projectedIndexExponent p : ℝ) * log p
        ≤ ∑ p ∈ D.indexCertificatePrimes,
            (finrank ℂ D.ramifiedSourceForms * D.allowedLoss p) * log p := by
      apply Finset.sum_le_sum
      intro p _
      have hLoss := D.allowedLoss_nonneg p
      have hBound : (D.projectedIndexExponent p : ℝ) ≤
          D.allowedLoss p / 2 * finrank ℂ D.SourceForm := Nat.floor_le (by positivity)
      have hCost := mul_le_mul_of_nonneg_right hDim hLoss
      apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg p)
      linarith only [hBound, hCost]
    _ = finrank ℂ D.ramifiedSourceForms *
        ∑ p ∈ D.indexCertificatePrimes, D.allowedLoss p * log p := by
      rw [mul_sum]
      simp only [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (D.sum_allowedLoss_mul_log_le D.indexCertificatePrimes) (Nat.cast_nonneg _)

/-- For a family with members in several translates the same finite
prime product is raised to the number of translates. -/
theorem indexLe_projectedPoincare_many_prime_product (t : Finset D.chosenGL)
    {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i, ∃ s ∈ t, y i ∈ D.projectedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (log ((D.projectedIndexProduct ^ #t : ℕ) : ℝ)) D.gainExponent := by
  rw [Nat.cast_pow, Real.log_pow]
  refine TwistedLattice.indexLe_card_mul t (fun s _ n z hz ↦ ?_) hy
  choose φ hφ heq using hz
  simpa only [heq] using D.indexLe_projectedPoincare_prime_product s φ hφ

end New.Data

end
