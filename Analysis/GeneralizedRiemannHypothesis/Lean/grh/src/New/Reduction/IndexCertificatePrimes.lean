import New.UpperBound.Divisibility.LocalDivisibility

/-!
# The finite support of the original target index certificates

The signed gain exponent still applies at every prime. For the index
certificate, all original projected forms already satisfy the scaled
integrality condition except at the small nonsplit exceptional primes
and the level prime. The carrying matrix at every other prime is the
identity.
-/

noncomputable section

namespace New.Data

open Finset Parameters Real

set_option autoImplicit false
set_option maxHeartbeats 640000

variable {P : Parameters} (D : Data P)

/-- Only these primes require a matrix certificate for the original
projected source families. -/
def indexCertificatePrimes : Finset ℕ := by
  classical
  exact D.smallNonsplitPrimes.filter D.IsExceptional ∪ {D.N}

theorem indexCertificatePrimes_subset :
    D.indexCertificatePrimes ⊆ D.smallNonsplitPrimes ∪ {D.N} := by
  classical
  unfold indexCertificatePrimes
  exact Finset.union_subset_union (Finset.filter_subset _ _) (fun _ hk ↦ hk)

variable {D}

/-- Outside the finite index support the original loss already pays
for the signed divisibility of every integral source form. -/
theorem IsChainDatum.gaugeLe_compositeLift_outside_indexCertificatePrimes
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {ϑ : D.Twist}
    {Ψ : D.Translations →₀ ℂ} (hΨ : IsChainDatum ϑ Ψ)
    (hp : p ∉ D.indexCertificatePrimes) (hQ : p.Coprime ϑ.normQ)
    {φ : D.SourceForm} (hφ : φ ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ (D.allowedLoss p - D.gain p)) (compositeLift ϑ Ψ φ) := by
  classical
  have hOut : p ∉ D.smallNonsplitPrimes.filter D.IsExceptional ∪ {D.N} := hp
  have hN : p ≠ D.N := notMem_singleton.1 (notMem_union.1 hOut).2
  obtain ⟨Ψ', hΨ', h_eq⟩ := hΨ.exists_isWeakChainDatum_compositeLift_eq
  rw [h_eq]
  by_cases hSmall : p ∈ D.smallNonsplitPrimes
  · have hExceptional : ¬D.IsExceptional p := fun h ↦
      (notMem_union.1 hOut).1 (mem_filter.2 ⟨hSmall, h⟩)
    have hNonsplit : D.IsSmallNonsplit p := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hSmall
    have hPaid := mul_collisionSum_le_loss (D := D) hNonsplit hExceptional
    rw [allowedLoss, ite_eq_left hSmall]
    exact (hΨ'.gaugeLe_restrictedChain_collisionSum hQ hφ hNonsplit).rpow_mono (by linarith)
  · have hd : p ≠ P.d := by
      rintro rfl
      exact hSmall (mem_smallNonsplitPrimes_iff_isSmallNonsplit.2
        ⟨D.lt_of_hasLogBound, by simp [chiK, ZMod.natCast_self]⟩)
    have hCases := chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes hSmall
    rw [allowedLoss, ite_eq_right hSmall, ite_eq_right hN, D.gain_eq_zero hCases, sub_zero, rpow_zero]
    exact hΨ'.gaugeLe_restrictedChain_one hQ hφ hN hd

end New.Data

end
