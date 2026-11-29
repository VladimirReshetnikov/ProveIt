import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation

/-! A marked cyclic shift can be separated from the unmarked shifts in the
two-by-two matrix that records the norm homotopy. -/

namespace HomotopyShift
open Matrix
variable {R : Type*} [Ring R]

/-- A diagonal unmarked shift commutes with the marked block. -/
theorem marked_commute (T s C : R) (hT : Commute T C) (hs : Commute s C) :
    Commute !![T,s;0,T] !![C,0;0,C] := by
  change _ * _ = _ * _
  simp [hT.eq, hs.eq]

private theorem diag_pow (C : R) (n : ℕ) : !![C,0;0,C] ^ n = !![C^n,0;0,C^n] := by
  induction n with
  | zero => simp only [pow_zero]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  | succ n ih => rw [pow_succ, ih]; simp [pow_succ]

/-- In characteristic p the upper-right coefficient of the p-th power is unchanged by C. -/
theorem marked_power {p : ℕ} (hp : p.Prime) (hpR : (p : R) = 0) (T s C : R)
    (hT : Commute T C) (hs : Commute s C) :
    (!![T+C,s;0,T+C] ^ p) 0 1 = (!![T,s;0,T] ^ p) 0 1 := by
  have split : !![T+C,s;0,T+C] = !![T,s;0,T] + !![C,0;0,C] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply]
  have hzero : (p : Matrix (Fin 2) (Fin 2) R) = 0 := by
    rw [← Matrix.diagonal_natCast]
    simp [hpR]
  obtain ⟨q, hq⟩ := (marked_commute T s C hT hs).exists_add_pow_prime_eq hp
  rw [split, hq, hzero, diag_pow]
  simp

#print axioms marked_power
end HomotopyShift
