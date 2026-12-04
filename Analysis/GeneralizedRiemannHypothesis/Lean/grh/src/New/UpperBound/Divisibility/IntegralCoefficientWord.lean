import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Bounded coordinates of original integral source parameters
-/

noncomputable section

namespace New

open Module
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 410000

variable {R : Type*} [CommRing R] {n : ℕ} (b : Basis (Fin n) ℤ R)

private def sourceDigits (q : ℕ) (x : R) : List ℕ :=
  List.ofFn (fun i : Fin n ↦ ((b.repr x i : ℤ) : ZMod q).val)

/-- A source numerator or denominator is specified at precision
`q` by its bounded global integral-basis coefficients. -/
def sourceIntegralWord (q : ℕ) (x : R) : ℕ :=
  Nat.ofDigits q (sourceDigits b q x)

private theorem sourceDigits_lt {q : ℕ} [NeZero q] (x : R) :
    ∀ y ∈ sourceDigits b q x, y < q := by
  intro y hy
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
  exact ZMod.val_lt _

theorem source_integral_word_lt {q : ℕ} (hq : 1 < q) (x : R) :
    sourceIntegralWord b q x < q^n := by
  have : NeZero q := ⟨by omega⟩
  simpa only [sourceIntegralWord, sourceDigits, List.length_ofFn] using
    Nat.ofDigits_lt_base_pow_length hq (sourceDigits_lt b x)

private theorem source_integral_word_digit {q : ℕ} [NeZero q] (x : R)
    (i : Fin n) :
    (sourceIntegralWord b q x / q^i.val) % q =
      ((b.repr x i : ℤ) : ZMod q).val := by
  have hi : i.val < (sourceDigits b q x).length := by
    simpa only [sourceDigits, List.length_ofFn] using i.isLt
  rw [sourceIntegralWord, Nat.ofDigits_div_pow_eq_ofDigits_drop _ (NeZero.pos _) _ (sourceDigits_lt b x),
    List.drop_eq_getElem_cons hi, Nat.ofDigits_cons, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (sourceDigits_lt b x _ (List.getElem_mem hi))]
  simp only [sourceDigits, List.getElem_ofFn]

/-- To evaluate an original integral numerator or denominator, use
only this bounded word and the images of the fixed global basis.
The scalar ring map enforces reduction at the evaluation precision. -/
theorem source_integral_word_reads {A : Type*} [CommRing A] {q : ℕ} [NeZero q]
    (scalar : ZMod q →+* A) (f : R →+* A) (x : R) :
    ∑ i : Fin n, scalar (((sourceIntegralWord b q x / q^i.val) % q : ℕ) : ZMod q) *
      f (b i) = f x := by
  simp_rw [source_integral_word_digit b x, ZMod.natCast_zmod_val, map_intCast]
  calc
    _ = f (∑ i, b.repr x i • b i) := by
      rw [map_sum]
      simp only [zsmul_eq_mul, map_mul, map_intCast]
    _ = _ := by rw [b.sum_repr]

end New

end
