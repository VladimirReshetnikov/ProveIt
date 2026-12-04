import New.Reduction.IndexCertificatePrimes
import New.Reduction.ShortAndEnough

/-!
# The finite certificates for the original target index
-/

noncomputable section

namespace New.Data

open Finset Parameters Real

set_option autoImplicit false
set_option maxHeartbeats 640000

variable {P : Parameters} {D : Data P}

/-- The exact target-lattice integrality condition, with the
original rounded gain, holds for each integral projected source form
at every prime outside the certificate support. -/
theorem projectedPoincare_mem_scaledIntegral_outside_indexCertificatePrimes
    {ι : PrimePadicIso} (s : D.chosenGL) (hp : (ι.prime : ℕ) ∉ D.indexCertificatePrimes)
    {φ : D.ramifiedSourceForms} (hφ : φ ∈ D.integralRamified) :
    D.projectedPoincare s φ ∈ D.targetLattice.scaledIntegralVectors ι (D.gainExponent ι.prime) := by
  let : Fact (Nat.Prime ι.prime) := ⟨ι.prime.prop⟩
  let : PadicPlace ι.prime := ι.place
  exact D.projectedPoincare_mem_integralVectors s fun _ _ hΨ hQ ↦
    hΨ.gaugeLe_compositeLift_outside_indexCertificatePrimes hp hQ (hφ ι)

/-- An original family of projected integral forms has the target
index bound from a finite loss schedule and exact local matrix
certificates on its support. Outside that support the identity
matrix meets the same scaled lattice condition. -/
theorem indexLe_of_finite_target_certificates {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i, ∃ s : D.chosenGL, y i ∈ D.projectedPoincare s '' D.integralRamified)
    (loss : ℕ → ℕ) {δ : ℝ}
    (hSum : ∑ l ∈ D.indexCertificatePrimes, (loss l : ℝ) * log l ≤ δ)
    (hLocal : ∀ ι : PrimePadicIso, (ι.prime : ℕ) ∈ D.indexCertificatePrimes →
      ∃ u : Matrix (Fin n) (Fin n) ι.integers,
        u.det ∣ ((ι.prime : ℕ) : ι.integers) ^ loss ι.prime ∧
        ∀ i, ∑ j : Fin n, u i j • y j ∈
          D.targetLattice.scaledIntegralVectors ι (D.gainExponent ι.prime)) :
    D.targetLattice.IndexLe y δ D.gainExponent := by
  classical
  let e (l : ℕ) : ℝ := if l ∈ D.indexCertificatePrimes then loss l else 0
  refine ⟨e, fun l ↦ by dsimp [e]; split_ifs <;> positivity, ?_, ?_⟩
  · intro U _
    calc
      ∑ l ∈ U, e l * log l =
          ∑ l ∈ U.filter (· ∈ D.indexCertificatePrimes), (loss l : ℝ) * log l := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun l _ ↦ by simp only [e]; split_ifs <;> simp
      _ ≤ ∑ l ∈ D.indexCertificatePrimes, (loss l : ℝ) * log l :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ (mem_filter.1 hl).2)
          fun l _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
      _ ≤ δ := hSum
  · intro ι
    by_cases hLive : (ι.prime : ℕ) ∈ D.indexCertificatePrimes
    · obtain ⟨u, hu, hm⟩ := hLocal ι hLive
      refine ⟨u, ?_, hm⟩
      simp only [e, ite_eq_left hLive, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
      exact ι.inv_pow_le_norm_of_dvd hu
    · refine ⟨1, by simp [e, hLive], fun i ↦ ?_⟩
      obtain ⟨s, φ, hφ, heq⟩ := hy i
      simpa [Matrix.one_apply, heq] using
        projectedPoincare_mem_scaledIntegral_outside_indexCertificatePrimes (ι := ι) s hLive hφ

end New.Data

end
