import Std

/-! Finite quadrant index on a dyadic grid. No analytic hypothesis is
    used in the cancellation, selection, or terminal-cell theorems. -/
namespace SignDescent

structure Label where
  right : Bool
  above : Bool
deriving DecidableEq

def height (p : Label) : Int := if p.above then 1 else 0

def edge (p q : Label) : Int :=
  if p.right && q.right then height q - height p else 0

theorem reverseEdge (p q : Label) : edge q p = -edge p q := by
  cases p with | mk a b =>
    cases q with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> decide

abbrev Grid := Nat → Nat → Label

def edgeSum (step : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => edgeSum step n + step n

def horizontal (g : Grid) (x y : Nat) : Int :=
  edgeSum (fun i => edge (g i y) (g (i+1) y)) x

def vertical (g : Grid) (x y : Nat) : Int :=
  edgeSum (fun j => edge (g x j) (g x (j+1))) y

def box (g : Grid) (a b c d : Nat) : Int :=
  horizontal g b c - horizontal g a c + vertical g b d - vertical g b c
  - (horizontal g b d - horizontal g a d) - (vertical g a d - vertical g a c)

theorem splitBox (g : Grid) (a b c d u v : Nat) :
    box g a b c d = box g a u c v + box g u b c v +
                    box g u b v d + box g a u v d := by
  unfold box; omega

def square (g : Grid) (a c n : Nat) := box g a (a+n) c (c+n)

theorem splitSquare (g : Grid) (a c n : Nat) :
    square g a c (n+n) =
    square g a c n + square g (a+n) c n +
    square g (a+n) (c+n) n + square g a (c+n) n := by
  simpa [square, Nat.add_assoc] using
    splitBox g a (a+(n+n)) c (c+(n+n)) (a+n) (c+n)

def descend (g : Grid) : Nat → Nat → Nat → Nat × Nat
  | 0, a, c => (a,c)
  | k+1, a, c =>
    let n := 2^k
    if square g a c n != 0 then descend g k a c
    else if square g (a+n) c n != 0 then descend g k (a+n) c
    else if square g (a+n) (c+n) n != 0 then descend g k (a+n) (c+n)
    else descend g k a (c+n)

theorem descendCorrect (g : Grid) (k a c : Nat) (nz : square g a c (2^k) ≠ 0) :
    let p := descend g k a c
    a ≤ p.1 ∧ p.1 < a+2^k ∧ c ≤ p.2 ∧ p.2 < c+2^k ∧ square g p.1 p.2 1 ≠ 0 := by
  induction k generalizing a c with
  | zero => simpa [descend] using nz
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, splitSquare] at nz
    simp only [descend, bne_iff_ne, ne_eq, Nat.pow_succ, Nat.mul_two]
    split
    · rename_i h
      obtain ⟨h1,h2,h3,h4,h5⟩ := ih a c h
      exact ⟨h1, by omega, h3, by omega, h5⟩
    · rename_i hn
      split
      · rename_i h
        obtain ⟨h1,h2,h3,h4,h5⟩ := ih (a+2^k) c h
        exact ⟨by omega, by omega, h3, by omega, h5⟩
      · rename_i hn'
        split
        · rename_i h
          obtain ⟨h1,h2,h3,h4,h5⟩ := ih (a+2^k) (c+2^k) h
          exact ⟨by omega, by omega, by omega, by omega, h5⟩
        · rename_i hn''
          have z₁ := Decidable.of_not_not hn
          have z₂ := Decidable.of_not_not hn'
          have z₃ := Decidable.of_not_not hn''
          have h : square g a (c+2^k) (2^k) ≠ 0 := by
            simpa [z₁,z₂,z₃] using nz
          obtain ⟨h1,h2,h3,h4,h5⟩ := ih a (c+2^k) h
          exact ⟨h1, by omega, by omega, by omega, h5⟩

def cycle (a b c d : Label) := edge a b + edge b c + edge c d + edge d a

theorem unitSquare (g : Grid) (i j : Nat) :
    square g i j 1 = cycle (g i j) (g (i+1) j) (g (i+1) (j+1)) (g i (j+1)) := by
  simp only [square, box, horizontal, vertical, edgeSum, cycle]
  have h₁ := reverseEdge (g i (j+1)) (g (i+1) (j+1))
  have h₂ := reverseEdge (g i j) (g i (j+1))
  omega

/-- With all first coordinates of the same sign the index is a telescoping
sum or identically zero. The same is true with constant second sign. -/
theorem hasBothSigns (a b c d : Label) (nz : cycle a b c d ≠ 0) :
    ¬(a.right = b.right ∧ a.right = c.right ∧ a.right = d.right) ∧
    ¬(a.above = b.above ∧ a.above = c.above ∧ a.above = d.above) := by
  revert nz
  cases a with | mk a₁ a₂ =>
    cases b with | mk b₁ b₂ =>
      cases c with | mk c₁ c₂ =>
        cases d with | mk d₁ d₂ =>
          cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
            cases c₁ <;> cases c₂ <;> cases d₁ <;> cases d₂ <;> decide

#print axioms splitBox
#print axioms descendCorrect
#print axioms unitSquare
#print axioms hasBothSigns
end SignDescent
