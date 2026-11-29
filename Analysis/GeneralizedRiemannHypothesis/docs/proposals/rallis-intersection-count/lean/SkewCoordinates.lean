import Mathlib.LinearAlgebra.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-! # Coordinates of skew matrices on cyclic summands of unequal lengths

Use a common denominator for the torsion entries. The predicate `allowed i j`
specifies the subgroup for that entry, determined by the smaller exponent.
-/

namespace RallisShell

variable {A : Type*} [AddCommGroup A]

/-- Coordinates in a basis (1,ω) with ω + conjugate(ω) = 1. -/
def traceOneConj (x : A × A) : A × A := (x.1 + x.2, -x.2)

/-- Every anti-invariant element is uniquely (a, -2a), including in residue
characteristic two. This uses the additive law alone. -/
def traceZeroEquiv : A ≃ {x : A × A // x + traceOneConj x = 0} where
  toFun a := ⟨(a, -(a+a)), Prod.ext (by simp [traceOneConj, ← add_assoc]) (by simp [traceOneConj])⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨a,b⟩, hx⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h := congrArg Prod.fst hx
      change a + (a + b) = 0 at h
      rw [← add_assoc] at h
      exact neg_eq_of_add_eq_zero_right h

theorem card_traceZero : Nat.card {x : A × A // x + traceOneConj x = 0} = Nat.card A :=
  Nat.card_congr traceZeroEquiv.symm

variable {I V : Type*} [LinearOrder I]
variable (allowed : I → I → Set V) (J : V → V)

def StrictUpper (I : Type*) [LT I] := {p : I × I // p.1 < p.2}

def UpperData :=
  ((i : I) → {a : V // a ∈ allowed i i ∧ J a = a}) ×
  ((p : StrictUpper I) → {a : V // a ∈ allowed p.val.1 p.val.2})

def SkewMatrices := {M : I → I → V // (∀ i j, M i j ∈ allowed i j) ∧
                                       (∀ i j, J (M i j) = M j i)}

/-- In applications J(a) = -conjugate(a). Only the involution property and
compatibility of the allowed entries with swapping the two slots are used. -/
def skewUpperEquiv (hJ : Function.Involutive J)
    (hswap : ∀ i j a, a ∈ allowed i j → J a ∈ allowed j i) :
    SkewMatrices allowed J ≃ UpperData allowed J where
  toFun M := (fun i ↦ ⟨M.val i i, M.prop.1 i i, M.prop.2 i i⟩,
              fun p ↦ ⟨M.val p.val.1 p.val.2, M.prop.1 _ _⟩)
  invFun u := ⟨fun i j ↦ if h : i < j then (u.2 ⟨(i,j), h⟩).val
                         else if h' : j < i then J (u.2 ⟨(j,i), h'⟩).val
                         else (u.1 i).val, by
    constructor
    · intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h]
      · subst j
        simpa using (u.1 i).prop.1
      · simpa [not_lt_of_gt h, h] using hswap j i _ (u.2 ⟨(j,i), h⟩).prop
    · intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, not_lt_of_gt h]
      · subst j
        simpa using (u.1 i).prop.2
      · simp [h, not_lt_of_gt h, hJ _]⟩
  left_inv M := by
    apply Subtype.ext
    funext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst j
      simp
    · simpa [not_lt_of_gt h, h] using M.prop.2 j i
  right_inv u := by
    apply Prod.ext
    · funext i
      apply Subtype.ext
      simp
    · funext p
      apply Subtype.ext
      rcases p with ⟨⟨i,j⟩, hij⟩
      simp [hij]

/-- Count mixed-exponent entries without treating all slots as equally large. -/
theorem card_skewMatrices [Fintype I] [Fintype (StrictUpper I)]
    (hJ : Function.Involutive J)
    (hswap : ∀ i j a, a ∈ allowed i j → J a ∈ allowed j i) :
    Nat.card (SkewMatrices allowed J) =
      (∏ i : I, Nat.card {a : V // a ∈ allowed i i ∧ J a = a}) *
      (∏ p : StrictUpper I, Nat.card {a : V // a ∈ allowed p.val.1 p.val.2}) := by
  rw [Nat.card_congr (skewUpperEquiv allowed J hJ hswap)]
  unfold UpperData
  rw [Nat.card_prod, Nat.card_pi, Nat.card_pi]

#print axioms card_traceZero
#print axioms skewUpperEquiv
#print axioms card_skewMatrices

end RallisShell
