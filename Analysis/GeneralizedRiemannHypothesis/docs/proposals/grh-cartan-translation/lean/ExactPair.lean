import Mathlib.GroupTheory.Index

/-! A finite two-periodic complex with equal-size terms is exact at its
second term if it is exact at its first. -/

namespace CartanShortening

theorem exact_other_term {C₀ C₁ : Type*} [AddCommGroup C₀] [AddCommGroup C₁]
    [Finite C₀] [Finite C₁] (f : C₀ →+ C₁) (g : C₁ →+ C₀)
    (hcard : Nat.card C₀ = Nat.card C₁) (h₀ : f.ker = g.range)
    (h₁ : f.range ≤ g.ker) : g.ker = f.range := by
  have both : Nat.card f.range * Nat.card g.range =
      Nat.card g.ker * Nat.card g.range := by
    calc Nat.card f.range * Nat.card g.range
        = Nat.card f.ker * Nat.card f.range := by rw [h₀, Nat.mul_comm]
      _ = Nat.card C₀ := AddSubgroup.card_ker_mul_card_range f
      _ = Nat.card C₁ := hcard
      _ = Nat.card g.ker * Nat.card g.range :=
        (AddSubgroup.card_ker_mul_card_range g).symm
  exact (AddSubgroup.eq_of_le_of_card_ge h₁
    (Nat.eq_of_mul_eq_mul_right Nat.card_pos both).ge).symm

end CartanShortening

#print axioms CartanShortening.exact_other_term
