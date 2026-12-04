import New.Reduction.IndexCertificatePrimeTest
import New.Reduction.ProjectedIndexEnvelope
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Natural source inputs to the index-prime and exponent programs
-/

noncomputable section

namespace New.Data

open Finset Module Real

set_option autoImplicit false
set_option maxHeartbeats 630000

variable {P : Parameters} (D : Data P)

/-- The original support test uses the integral cutoff already in the
source data, including for primes below the level. -/
theorem mem_indexCertificatePrimes_iff_bounded {p : ℕ} :
    p ∈ D.indexCertificatePrimes ↔ p = D.N ∨
      p.Prime ∧ p < D.natX₁ ∧ chiK P.d p = -1 ∧ ¬D.m ∣ p - 1 ∧ ¬D.m ∣ p + 1 ∧
        ∃ u : (ZMod P.q₀)ˣ, (u : ZMod P.q₀) = -(p : ZMod P.q₀) ∧ Odd (orderOf u) ∧
          p ^ (orderOf u - 1) < D.m := by
  classical
  by_cases hN : p = D.N
  · simp [indexCertificatePrimes, hN]
  by_cases hPrime : p.Prime
  · let : Fact p.Prime := ⟨hPrime⟩
    have cutoff : ⌈D.x₁⌉₊ = D.natX₁ := by
      change ⌈exp D.logX₁⌉₊ = _
      rw [D.exp_logX₁, Nat.ceil_natCast]
    simpa only [hN, false_or, hPrime, true_and, cutoff] using
      (D.mem_indexCertificatePrimes_iff_modular hN)
  · have hOut : p ∉ D.indexCertificatePrimes := by
      intro hMem
      rcases mem_union.1 hMem with hExceptional | hLevel
      · exact hPrime (mem_filter.1 (mem_filter.1 hExceptional).1).2.1
      · exact hN (mem_singleton.1 hLevel)
    simp [hOut, hN, hPrime]

/-- The original exponent at the level is exactly a product of the
source's natural data. -/
theorem projectedIndexExponent_at_level :
    D.projectedIndexExponent D.N = D.m * D.f * D.natB * finrank ℂ D.SourceForm := by
  have hN : D.N ∉ D.smallNonsplitPrimes := by
    intro hMem
    have hBelow := (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hMem).1
    exact (not_lt_of_ge (show D.x₁ ≤ (D.N : ℝ) from D.le_of_hasLogBound)) hBelow
  rw [projectedIndexExponent, allowedLoss, ite_eq_right hN, ite_eq_left rfl, ← D.cast_natB]
  have hCast : (2 * (D.m : ℝ) * D.f * D.natB / 2) * finrank ℂ D.SourceForm =
      (↑(D.m * D.f * D.natB * finrank ℂ D.SourceForm) : ℝ) := by push_cast; ring
  rw [hCast, Nat.floor_natCast]

/-- At a selected off-level prime the half-loss uses one logarithmic
numerator divided by the actual prime. -/
theorem halfLoss_at_exceptional {p : ℕ}
    (hN : p ≠ D.N) (hMem : p ∈ D.indexCertificatePrimes) :
    (D.allowedLoss p / 2) * finrank ℂ D.SourceForm =
      (D.f : ℝ) * D.a * finrank ℂ D.SourceForm * log D.natB ^ 2 / p := by
  classical
  have hSmall : p ∈ D.smallNonsplitPrimes := by
    rcases mem_union.1 hMem with hExc | hLevel
    · exact (mem_filter.1 hExc).1
    · exact (hN (mem_singleton.1 hLevel)).elim
  obtain ⟨_, _, _, hMinus, hPlus, _⟩ :=
    ((D.mem_indexCertificatePrimes_iff_bounded).1 hMem).resolve_left hN
  have hMod : ¬D.IsPlusMinusOneModLifts p := not_or.2 ⟨hMinus, hPlus⟩
  have hLog : D.logB = log D.natB := by rw [← D.exp_logB, Real.log_exp]
  rw [allowedLoss, ite_eq_left hSmall, loss, ite_eq_right hMod, hLog]
  ring

/-- Every selected off-level exponent is computed by natural division
of one shared rounded logarithmic numerator by the actual prime. -/
theorem projectedIndexExponent_at_exceptional {p : ℕ}
    (hN : p ≠ D.N) (hMem : p ∈ D.indexCertificatePrimes) :
    D.projectedIndexExponent p =
      ⌊(D.f : ℝ) * D.a * finrank ℂ D.SourceForm * log D.natB ^ 2⌋₊ / p := by
  rw [← Nat.floor_div_natCast, projectedIndexExponent, D.halfLoss_at_exceptional hN hMem]

/-- The bounded scan contains every prime that carries an index loss. -/
theorem indexCertificatePrimes_subset_scan :
    D.indexCertificatePrimes ⊆ range (D.N + 1 + D.natX₁) := by
  intro p hp
  apply mem_range.2
  rcases (D.mem_indexCertificatePrimes_iff_bounded.1 hp) with hN | h
  · omega
  · have hCut := h.2.1
    omega

/-- The original natural index product uses the same bounded scan and
its two explicit exponent branches. -/
theorem projectedIndexProduct_eq_arithmetic :
    D.projectedIndexProduct =
      ∏ p ∈ (range (D.N + 1 + D.natX₁)).filter (· ∈ D.indexCertificatePrimes),
        p ^ (if p = D.N then D.m * D.f * D.natB * finrank ℂ D.SourceForm
          else ⌊(D.f : ℝ) * D.a * finrank ℂ D.SourceForm * log D.natB ^ 2⌋₊ / p) := by
  have hFilter : (range (D.N + 1 + D.natX₁)).filter (· ∈ D.indexCertificatePrimes) =
      D.indexCertificatePrimes := by
    ext p
    exact ⟨fun h ↦ (mem_filter.1 h).2,
      fun h ↦ mem_filter.2 ⟨D.indexCertificatePrimes_subset_scan h, h⟩⟩
  rw [projectedIndexProduct, hFilter]
  refine prod_congr rfl fun p hp ↦ ?_
  by_cases hN : p = D.N
  · rw [hN, D.projectedIndexExponent_at_level, ite_eq_left (Eq.refl D.N)]
  · simp only [ite_eq_right hN, D.projectedIndexExponent_at_exceptional hN hp]

end New.Data

end
