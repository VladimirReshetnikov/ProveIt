import Std

/- A division-free construction of the numerator in the one-seed frame.
   split x y a b adds the weights of the paths on which b copies of y
   arrive before a copies of x.  Inputs x and y satisfy x+y=1.
   For a=b=j>0 the paths have length at most 2j-1. -/

namespace SeedNumerator

open Lean.Grind

variable {R : Type} [CommRing R]

def split (x y : R) : Nat → Nat → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, b + 1 =>
    x * split x y a (b + 1) + y * split x y (a + 1) b
termination_by a b => a + b

/-- Complementary path probabilities sum to one. -/
theorem complement (x y : R) (h : x + y = 1) (a b : Nat) (hab : 0 < a + b) :
    split x y a b + split y x b a = 1 := by
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b => simp [split]; grind
  | succ a =>
    cases b with
    | zero => simp [split]; grind
    | succ b =>
      have hl := complement x y h a (b+1) (by omega)
      have hr := complement x y h (a+1) b (by omega)
      rw [split.eq_3, split.eq_3]
      grind
termination_by a + b

/-- Every winning path contains at least b factors of y. -/
theorem has_factor (x y : R) (a b : Nat) :
    ∃ z : R, split x y a b = y ^ b * z := by
  cases b with
  | zero =>
    exact ⟨1, by rw [split]; grind⟩
  | succ b =>
    cases a with
    | zero =>
      exact ⟨0, by rw [split]; grind⟩
    | succ a =>
      obtain ⟨u, hu⟩ := has_factor x y a (b+1)
      obtain ⟨v, hv⟩ := has_factor x y (a+1) b
      refine ⟨x*u+v, ?_⟩
      rw [split, hu, hv, Semiring.pow_succ]
      grind
termination_by a + b

/-- Transport the recurrence through conjugation (or any ring map). -/
theorem map_split {S : Type} [CommRing S] (f : R → S)
    (h0 : f 0 = 0) (h1 : f 1 = 1)
    (ha : ∀ u v, f (u+v) = f u + f v)
    (hm : ∀ u v, f (u*v) = f u * f v)
    (x y : R) (a b : Nat) : f (split x y a b) = split (f x) (f y) a b := by
  cases b with
  | zero => simpa [split] using h1
  | succ b =>
    cases a with
    | zero => simpa [split] using h0
    | succ a =>
      rw [split.eq_3, split.eq_3, ha, hm, hm,
        map_split f h0 h1 ha hm x y a (b+1),
        map_split f h0 h1 ha hm x y (a+1) b]
termination_by a + b

/-- The two numerators have the exact sum and divisibilities used by the frame. -/
theorem certificate (x y : R) (h : x+y = 1) (j : Nat) (hj : 0<j) :
    split x y j j + split y x j j = 1 ∧
    (∃ u : R, split x y j j = y^j*u) ∧
    (∃ v : R, split y x j j = x^j*v) :=
  ⟨complement x y h j j (by omega), has_factor x y j j, has_factor y x j j⟩

#print axioms certificate
#print axioms map_split

end SeedNumerator
