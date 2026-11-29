import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace FiniteKatz

/-- The exact factorial valuation used at both powers in a return. -/
theorem factorial_valuation_at_prime_power {p : ℕ} [Fact p.Prime] (s : ℕ) :
    (p - 1) * padicValNat p (p ^ s).factorial = p ^ s - 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have digits : p.digits (p ^ s) = List.replicate s 0 ++ [1] := by
    simpa [Nat.digits_of_lt p 1 one_ne_zero hp] using
      (Nat.digits_base_pow_mul (k := s) hp (m := 1) Nat.zero_lt_one)
  rw [sub_one_mul_padicValNat_factorial, digits]
  simp

#print axioms factorial_valuation_at_prime_power
end FiniteKatz
