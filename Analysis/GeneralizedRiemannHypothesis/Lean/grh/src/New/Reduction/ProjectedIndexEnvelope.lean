import New.Reduction.FiniteTargetIndex
import New.Reduction.ProjectedIndexCertificate

/-!
# A natural prime product bounding the original target index
-/

noncomputable section

namespace New.Data

open Finset Module Real

set_option autoImplicit false
set_option maxHeartbeats 640000

variable {P : Parameters} (D : Data P)

/-- Uniform integer cap for the carrying matrix exponent at a prime. -/
def projectedIndexExponent (p : ℕ) : ℕ :=
  ⌊(D.allowedLoss p / 2) * finrank ℂ D.SourceForm⌋₊

/-- The product of prime powers that bounds the index of one projected family. -/
def projectedIndexProduct : ℕ :=
  ∏ p ∈ D.indexCertificatePrimes, p ^ D.projectedIndexExponent p

/-- The actual projected family satisfies the original target-lattice
index condition with a finite natural prime product as its bound. -/
theorem indexLe_projectedPoincare_prime_product {n : ℕ}
    (s : D.chosenGL) (φ : Fin n → D.ramifiedSourceForms)
    (hφ : ∀ j, φ j ∈ D.integralRamified) :
    D.targetLattice.IndexLe (fun i ↦ D.projectedPoincare s (φ i))
      (log D.projectedIndexProduct) D.gainExponent := by
  classical
  have hPrime : ∀ p ∈ D.indexCertificatePrimes, p.Prime := by
    intro p hp
    rcases mem_union.1 hp with hMem | hN
    · exact (mem_filter.1 (mem_filter.1 hMem).1).2.1
    · simpa only [mem_singleton.1 hN] using D.N_prime
  refine indexLe_of_finite_target_certificates (D := D)
    (fun i ↦ ⟨s, φ i, hφ i, rfl⟩) D.projectedIndexExponent ?_ ?_
  · unfold projectedIndexProduct
    push_cast
    rw [Real.log_prod (fun p hp ↦ pow_ne_zero _ (by exact_mod_cast (hPrime p hp).ne_zero))]
    simp_rw [Real.log_pow]
    exact le_rfl
  · intro ι _
    obtain ⟨e, u, he, hDet, hInt⟩ := D.exists_projectedPoincare_local_index_certificate ι s φ hφ
    exact ⟨u, hDet.trans (pow_dvd_pow _ (Nat.le_floor he)), hInt⟩

end New.Data

end
