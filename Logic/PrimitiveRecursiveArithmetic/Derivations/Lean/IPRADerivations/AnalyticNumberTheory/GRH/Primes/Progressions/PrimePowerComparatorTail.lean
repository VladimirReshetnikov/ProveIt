import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.LiteralPrimeProductReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedCharacterTransfer
import Mathlib.Order.Interval.Finset.Nat

/-!
# Bound the part of the gcd comparator above the linear layer

The comparator and the literal packet product have the same first layer.
The two tails are charged separately. In the comparator each higher index
has prime base at most the integer square root of the cutoff and positive
exponent at most its binary floor logarithm.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerComparatorTail

open OneSidedCharacterTransfer (comparator primePowerIndices comparator_eq_primePowerProduct
  mem_primePowerIndices)
open LiteralPrimeProductReading (primeLayer)
open scoped BigOperators

private def higherIndices (y : ℕ) : Finset (ℕ × ℕ) :=
  (primePowerIndices y).filter (fun pk => pk.2 ≠ 1)

private def factor (m : ℕ) (pk : ℕ × ℕ) : ℕ := pk.1 ^ m.gcd (pk.1^pk.2-1)

private theorem product_at_first (m y : ℕ) :
    (∏ pk ∈ (primePowerIndices y).filter (fun pk => pk.2 = 1), factor m pk) = primeLayer m y := by
  classical
  symm
  unfold primeLayer
  refine Finset.prod_bij (fun p _ => (p,1)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
    have hy := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    exact Finset.mem_filter.mpr ⟨mem_primePowerIndices.mpr
      ⟨hy, (Nat.succ_le_of_lt hp'.pos).trans hy, hp', Nat.zero_lt_one, by simpa using hy⟩, rfl⟩
  · intro p _ q _ h
    exact congrArg Prod.fst h
  · rintro ⟨p,j⟩ h
    obtain ⟨hp, hj⟩ := Finset.mem_filter.mp h
    obtain ⟨hpy,_,hprime,_,_⟩ := mem_primePowerIndices.mp hp
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpy),hprime⟩,
      Prod.ext rfl hj.symm⟩
  · intro p _
    simp only [factor,pow_one]

private theorem higher_indices_card (y : ℕ) :
    (higherIndices y).card ≤ (y.sqrt+1)*Nat.log 2 y := by
  let T := (Finset.range (y.sqrt+1)).product (Finset.Ioc 0 (Nat.log 2 y))
  suffices h : higherIndices y ⊆ T by
    simpa only [T, Finset.product_eq_sprod, Finset.card_product, Finset.card_range, Nat.card_Ioc, Nat.sub_zero]
      using Finset.card_le_card h
  intro pk hpk
  obtain ⟨hi,hne⟩ := Finset.mem_filter.mp hpk
  obtain ⟨_,_,hp,hj,hcut⟩ := mem_primePowerIndices.mp hi
  have hj2 : 2 ≤ pk.2 := by omega
  have hp2 : pk.1^2 ≤ y :=
    (Nat.pow_le_pow_right hp.pos hj2).trans hcut
  have hlog : pk.2 ≤ Nat.log 2 y :=
    Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le pk.2).trans hcut)
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.2 hp2)),
    Finset.mem_Ioc.mpr ⟨hj,hlog⟩⟩

/-- The gcd comparator satisfies the same one-cutoff enclosure as the
literal prime product, with the same first-layer term and dyadic budget. -/
theorem comparator_sandwich (m y : ℕ) (hm : 0 < m) :
    let F := primeLayer m y
    let b := Nat.log 2 y
    let B := (b+1)*m*b*(y.sqrt+1)
    F ≤ comparator m y ∧ comparator m y ≤ F*2^B := by
  let b := Nat.log 2 y
  let F := primeLayer m y
  let H := ∏ pk ∈ higherIndices y, factor m pk
  have split : comparator m y = F*H := by
    rw [comparator_eq_primePowerProduct, show F = _ from (product_at_first m y).symm]
    exact (Finset.prod_filter_mul_prod_filter_not (s := primePowerIndices y)
      (p := fun pk => pk.2 = 1) (f := factor m)).symm
  have hH : 0 < H := by
    apply Finset.prod_pos
    intro pk hpk
    exact pow_pos (mem_primePowerIndices.mp (Finset.mem_filter.mp hpk).1).2.2.1.pos _
  have cell (pk : ℕ × ℕ) (hpk : pk ∈ higherIndices y) : factor m pk ≤ (2 : ℕ)^((b+1)*m) := by
    obtain ⟨hpy,_,hp,_,_⟩ := mem_primePowerIndices.mp (Finset.mem_filter.mp hpk).1
    have hpb := hpy.trans (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) y).le
    calc
      factor m pk ≤ pk.1^m := Nat.pow_le_pow_right hp.pos (Nat.gcd_le_left _ hm)
      _ ≤ (2^(b+1))^m := Nat.pow_le_pow_left hpb _
      _ = _ := (pow_mul _ _ _).symm
  have cap : H ≤ 2^((b+1)*m*b*(y.sqrt+1)) := by
    calc
      H ≤ ∏ _ ∈ higherIndices y, (2 : ℕ)^((b+1)*m) := Finset.prod_le_prod' cell
      _ = 2^(((b+1)*m)*(higherIndices y).card) := by rw [Finset.prod_const, ← pow_mul]
      _ ≤ 2^(((b+1)*m)*((y.sqrt+1)*b)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (higher_indices_card y))
      _ = _ := by congr 1; ring
  dsimp only
  rw [split]
  exact ⟨Nat.le_mul_of_pos_right _ hH, Nat.mul_le_mul_left _ cap⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerComparatorTail
