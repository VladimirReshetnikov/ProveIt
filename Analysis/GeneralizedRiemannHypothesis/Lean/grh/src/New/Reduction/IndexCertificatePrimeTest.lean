import New.Reduction.IndexCertificatePrimes

/-!
# Finite arithmetic for the source index-prime test
-/

noncomputable section

namespace New.Data

open Finset Parameters

set_option autoImplicit false
set_option maxHeartbeats 430000

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]

/-- The order used in the exceptional-prime test is the order of
`-p` modulo the base conductor. -/
theorem o₀_modular_order_of_inert (hχ : chiK P.d p = -1) :
    1 < P.q₀ ∧ ∃ u : (ZMod P.q₀)ˣ, (u : ZMod P.q₀) = -(p : ZMod P.q₀) ∧
      orderOf u = D.o₀ p := by
  let u := P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) (D.placeOfInt (-p))
  have hp : ¬p ∣ D.q₁ := fun h ↦
    Parameters.not_dvd_q₁_mul_d_of_inert (s := D.towerExp) hχ (dvd_mul_of_dvd_left h _)
  have hq : 18480 ≤ P.q₀ := Nat.le_of_dvd (NeZero.pos _) P.dvd_q₀
  refine ⟨by omega, u, ?_, rfl⟩
  simpa only [u, Int.cast_neg, Int.cast_natCast] using
    Parameters.placeClass_placeOfInt (s := D.towerExp) (Parameters.isCoprime_q₀_of_not_dvd hp).neg_left

private theorem order_budget_iff (r : ℕ) (hr : 0 < r) :
    r ≤ D.ceilLogLifts p ↔ p ^ (r - 1) < D.m := by
  change r ≤ Nat.clog p D.m ↔ _
  have hLower : r ≤ Nat.clog p D.m ↔ r - 1 < Nat.clog p D.m := by omega
  exact hLower.trans (Nat.lt_clog_iff_pow_lt (Fact.out : p.Prime).one_lt)

/-- Away from the level prime, the source index support is read by
the original prime cutoff, character, divisibility and modular-order
tests. The order cutoff itself is one natural power comparison. -/
theorem mem_indexCertificatePrimes_iff_modular (hN : p ≠ D.N) :
    p ∈ D.indexCertificatePrimes ↔
      p < ⌈D.x₁⌉₊ ∧ chiK P.d p = -1 ∧ ¬D.m ∣ p - 1 ∧ ¬D.m ∣ p + 1 ∧
        ∃ u : (ZMod P.q₀)ˣ, (u : ZMod P.q₀) = -(p : ZMod P.q₀) ∧ Odd (orderOf u) ∧
          p ^ (orderOf u - 1) < D.m := by
  classical
  unfold indexCertificatePrimes
  rw [mem_union, mem_singleton, or_iff_left hN, mem_filter]
  constructor
  · rintro ⟨hSmall, hExceptional⟩
    have hlt := mem_range.1 (mem_filter.1 hSmall).1
    obtain ⟨hχ, hDiv, hOdd, hOrder⟩ := hExceptional
    obtain ⟨-, u, hu, hOrd⟩ := D.o₀_modular_order_of_inert hχ
    have hPlusMinus : ¬D.m ∣ p - 1 ∧ ¬D.m ∣ p + 1 := by
      simpa only [IsPlusMinusOneModLifts, not_or] using hDiv
    have pos : 0 < orderOf u := orderOf_pos u
    exact ⟨hlt, hχ, hPlusMinus.1, hPlusMinus.2, u, hu, hOrd.symm ▸ hOdd,
      (D.order_budget_iff _ pos).1 (hOrd.symm ▸ hOrder)⟩
  · rintro ⟨hlt, hχ, hMinus, hPlus, u, hu, hOdd, hPow⟩
    obtain ⟨-, v, hv, hOrd⟩ := D.o₀_modular_order_of_inert hχ
    have same : u = v := Units.ext (hu.trans hv.symm)
    have pos : 0 < orderOf u := orderOf_pos u
    have hOrder := (D.order_budget_iff _ pos).2 hPow
    refine ⟨mem_filter.2 ⟨mem_range.2 hlt, Fact.out, ?_⟩,
      hχ, ?_, hOrd ▸ (same ▸ hOdd), hOrd ▸ (same ▸ hOrder)⟩
    · rw [hχ]; decide
    · exact not_or.2 ⟨hMinus, hPlus⟩

end New.Data

end
