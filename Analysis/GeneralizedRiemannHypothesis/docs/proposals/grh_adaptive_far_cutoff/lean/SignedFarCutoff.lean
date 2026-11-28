import New.Reduction.MainInequality

/-!
# Signed far-cutoff interface (candidate patch)

This file extracts the signed inequality already present inside the proof of
`New.Data.primeRemainder_le` at repository commit
`6e1b236f34f7840c014fac93343746acfa69223b`.

Status: proposed Lean source, NOT compiled or kernel-checked in this review.
There are no `sorry` placeholders. The adaptive construction and averaging
theorem are separate work; this file proves only their arithmetic interface.

The ratio of place counts is retained exactly so that the sparse set can be
chosen before a favorable far cutoff is selected.
-/

open Finset Real

namespace New

/-- The main inequality with the signed combination of far remainders retained.
The coefficient `#D.aPlaces / #D.bPlaces` is fixed once the tower and the sparse
set of places are chosen. -/
lemma Data.primeRemainder_le_signed {P : Parameters} (D : Data P) :
    primeRemainder P.d P.q₀ D.x ≤
      P.q₀.totient * ((#D.aPlaces : ℝ) / #D.bPlaces * D.logB ^ 5) / D.m +
        primeRemainder P.d P.q₀ D.x₁ -
        (#D.aPlaces : ℝ) / #D.bPlaces * primeRemainder P.d 1 D.x₁ := by
  have hm : (0 : ℝ) < D.m := Data.HasLogBound.pos D
  have ha : (0 : ℝ) < D.a := Data.HasLogBound.pos D
  have h_logB_pos : 0 < D.logB := Data.HasLogBound.pos D
  have h_aPlaces_pos : (0 : ℝ) < #D.aPlaces := by
    rw [D.card_aPlaces]
    exact Data.HasLogBound.pos D
  have h_card : (#D.aPlaces : ℝ) ≤ #D.bPlaces * D.logB := by
    rw [D.card_aPlaces]
    exact D.towerDeg_le_card_bPlaces_mul
  have h_bPlaces_pos : (0 : ℝ) < #D.bPlaces :=
    (mul_pos_iff_of_pos_right h_logB_pos).1 (h_aPlaces_pos.trans_le h_card)
  have h_main : D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 / D.m :=
    (le_div_iff₀' hm).2 (star_inequality D)
  calc
    primeRemainder P.d P.q₀ D.x =
        D.totalRemainder / (D.a * #D.bPlaces) +
          primeRemainder P.d P.q₀ D.x₁ -
          (#D.aPlaces : ℝ) / #D.bPlaces * primeRemainder P.d 1 D.x₁ := by
      rw [D.totalRemainder_eq]
      field
    _ ≤ D.f * D.a * D.logB ^ 5 / D.m / (D.a * #D.bPlaces) +
          primeRemainder P.d P.q₀ D.x₁ -
          (#D.aPlaces : ℝ) / #D.bPlaces * primeRemainder P.d 1 D.x₁ := by
      grw [h_main]
    _ = P.q₀.totient * ((#D.aPlaces : ℝ) / #D.bPlaces * D.logB ^ 5) / D.m +
          primeRemainder P.d P.q₀ D.x₁ -
          (#D.aPlaces : ℝ) / #D.bPlaces * primeRemainder P.d 1 D.x₁ := by
      rw [D.f_eq_card_aPlaces_mul, Nat.cast_mul]
      field

end New
