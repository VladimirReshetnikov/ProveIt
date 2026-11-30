import Std

/-! Exact congruence criterion for a Smith-diagonal presentation over the integers.
    The hypotheses `divisor i * ratio i = scale` are the integral pivot certificates.
    The index sets may be arbitrary. In the checker they are finite. -/
namespace SaturatedRows

def ModEq (m a b : Int) : Prop := ∃ k : Int, a = b + m * k

theorem exact (a b : Int) (h : a = b) (m : Int) : ModEq m a b :=
  ⟨0, by simp [h]⟩

theorem cancel_zero (m scale x : Int) (hs : scale ≠ 0) :
    ModEq (scale * m) (scale * x) 0 ↔ ModEq m x 0 := by
  constructor
  · rintro ⟨k, hk⟩
    have h : scale * x = scale * (m * k) := by simpa [Int.mul_assoc] using hk
    exact ⟨k, by simpa using Int.eq_of_mul_eq_mul_left (by omega : scale ≠ 0) h⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simp_all [Int.mul_assoc]⟩

def High {I J : Type} (m scale : Int) (pivot : I → Int) (head : I → Int)
    (tail : J → Int) : Prop :=
  (∃ b : I → Int, ∀ i, ModEq (scale * m) (scale * head i) (pivot i * b i))
  ∧ (∀ j, ModEq (scale * m) (scale * tail j) 0)

theorem diagonal_iff {I J : Type} (m scale : Int) (hs : scale ≠ 0)
    (pivot ratio head : I → Int) (tail : J → Int)
    (hdiv : ∀ i, pivot i * ratio i = scale) :
    High m scale pivot head tail ↔ ∀ j, ModEq m (tail j) 0 := by
  constructor
  · intro h j
    exact (cancel_zero m scale (tail j) hs).mp (h.2 j)
  · intro h
    constructor
    · refine ⟨fun i => ratio i * head i, fun i => exact _ _ ?_ _⟩
      rw [← Int.mul_assoc, hdiv]
    · intro j
      exact (cancel_zero m scale (tail j) hs).mpr (h j)

#print axioms SaturatedRows.diagonal_iff
end SaturatedRows
