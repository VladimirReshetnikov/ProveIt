import New.UpperBound.ElementaryDivisors.TwistingData
import Mathlib.Data.Nat.Digits.Defs

/-!
# The original depth from its alternating letters and exponent word

One initial parity bit determines the parity of every letter.
The depth comes from the literal exponent digits in letter-major order.
-/

noncomputable section

namespace New.FrobeniusCycle

open Fintype Finset Finsupp
open scoped BigOperators

variable {N k n : ℕ}
  {W R : Type} [CommRing W] [IsLocalRing W] [CommRing R]

/-- The parity at a natural letter position is computed from the initial
one and the parity of the position. -/
theorem isEven_natCast_from_initial (T : FrobeniusCycle N W R) (s : ℕ) :
    T.isEven (s : ZMod N) = if s % 2 = 0 then T.isEven 0 else !T.isEven 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, T.isEven_succ, ih]
    by_cases h : s % 2 = 0
    · have h' : s.succ % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : s.succ % 2 = 0 := by omega
      simp [h, h']

private theorem finiteLetter_eq_cast [NeZero N] (s : Fin N) : ZMod.finEquiv N s = (s.val : ZMod N) := by
  apply ZMod.val_injective N
  rw [ZMod.val_natCast_of_lt s.isLt]
  cases N with
  | zero => exact s.elim0
  | succ N => rfl

private def exponentDigits (β : Exponents N k n) : List ℕ :=
  List.ofFn fun z : Fin (N*k) =>
    let sb : Fin N × Fin k := finProdFinEquiv.symm z
    (β (sb.1.val : ZMod N)).val sb.2

private theorem exponentDigits_lt (β : Exponents N k n) : ∀ x ∈ exponentDigits β, x < n+2 := by
  intro x hx
  obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hx
  let sb : Fin N × Fin k := finProdFinEquiv.symm z
  let a := β (sb.1.val : ZMod N)
  have hSum : ∑ b : Fin k, a.val b = n := by rw [← Finsupp.degree_eq_sum, a.degree_eq]
  have hLe : a.val sb.2 ≤ ∑ b : Fin k, a.val b :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (a.val b)) (Finset.mem_univ sb.2)
  rw [hSum] at hLe
  exact hLe.trans_lt (by omega)

/-- Pack the actual exponents, with the variable index varying fastest. -/
def edgeDepthExponentWord (β : Exponents N k n) : ℕ := Nat.ofDigits (n+2) (exponentDigits β)

theorem edgeDepthExponentWord_lt (β : Exponents N k n) :
    edgeDepthExponentWord β < (n+2)^(N*k) := by
  simpa only [edgeDepthExponentWord, exponentDigits, List.length_ofFn] using
    Nat.ofDigits_lt_base_pow_length (by omega : 1 < n+2) (exponentDigits_lt β)

/-- The exact exponent at a natural letter and variable address is
one digit of the original exponent word. -/
theorem edgeDepthExponentWord_digit (β : Exponents N k n) (s : Fin N) (b : Fin k) :
    (edgeDepthExponentWord β / (n+2)^(b.val+k*s.val)) % (n+2) =
      (β (s.val : ZMod N)).val b := by
  let z : Fin (N*k) := finProdFinEquiv (s,b)
  have hz : z.val < (exponentDigits β).length := by
    simpa only [exponentDigits, List.length_ofFn] using z.isLt
  change (Nat.ofDigits (n+2) (exponentDigits β) / (n+2)^z.val) % (n+2) = _
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop z.val (by omega) _ (exponentDigits_lt β),
    List.drop_eq_getElem_cons hz, Nat.ofDigits_cons, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (exponentDigits_lt β _ (List.getElem_mem hz))]
  simp only [exponentDigits, List.getElem_ofFn]
  rw [show (⟨z.val, z.isLt⟩ : Fin (N*k)) = z from Fin.ext rfl]
  simp only [z, Equiv.symm_apply_apply]

variable [NeZero N]

/-- The original diagonal exponent is exactly the sum over the
literal letter-major exponent word and the initial parity bit. -/
theorem depth_eq_exponent_word_sum (T : FrobeniusCycle N W R) (r : ℕ) (β : Exponents N k n) :
    T.depth k n r β =
      ∑ s : Fin N, ∑ b : Fin k,
        ((edgeDepthExponentWord β / (n+2)^(b.val+k*s.val)) % (n+2)) *
          if (if s.val % 2 = 0 then T.isEven 0 else !T.isEven 0) ↔ r ≤ b.val then 1 else 0 := by
  have orig : T.depth k n r β = ∑ s : ZMod N, ∑ b : Fin k, (β s).val b * T.deepIndicator r (b,s) := by
    simp [depth, exponentOf, Finsupp.weight_eq_sum, sum_prod_type_right]
  rw [orig, ← (ZMod.finEquiv N).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  rw [edgeDepthExponentWord_digit, deepIndicator]
  rw [show (ZMod.finEquiv N).toEquiv s = (s.val : ZMod N) from finiteLetter_eq_cast s,
    isEven_natCast_from_initial]

/-- The numerical parity test used by the object depth expression
reads the original Boolean letter choice and the original word. -/
theorem depth_eq_exponent_word_bit_sum (T : FrobeniusCycle N W R) (r : ℕ) (β : Exponents N k n) :
    let initial : ℕ := if T.isEven 0 then 1 else 0
    T.depth k n r β =
      ∑ s : Fin N, ∑ b : Fin k,
        ((edgeDepthExponentWord β / (n+2)^(b.val+k*s.val)) % (n+2)) *
          if (s.val % 2 = 0 ↔ initial = 1) ↔ r ≤ b.val then 1 else 0 := by
  dsimp only
  rw [depth_eq_exponent_word_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  cases T.isEven 0 <;> by_cases hs : s.val % 2 = 0 <;> simp [hs]

end New.FrobeniusCycle

end
