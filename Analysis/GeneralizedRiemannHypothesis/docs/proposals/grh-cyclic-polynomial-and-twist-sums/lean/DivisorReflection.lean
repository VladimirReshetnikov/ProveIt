import Std

/-!
The order of a rational q-dilation identity at a nonzero point is a
difference of two consecutive root multiplicities. These elementary
lemmas isolate the two discrete arguments in the spherical-chain proof.
The analytic and linear-algebra inputs are specified by hypotheses.
-/
namespace SphericalChain

/-- Equal first differences and one common terminal value determine a
sequence backwards. This works on two distinct multiplicative q-orbits. -/
theorem recoverAtZero (a b : Nat → Int) (k : Nat)
    (tail : a k = b k)
    (step : ∀ i, i < k → a i - a (i+1) = b i - b (i+1)) :
    a 0 = b 0 := by
  induction k with
  | zero => exact tail
  | succ k ih =>
    apply ih
    · have h := step k (by omega)
      omega
    · intro i hi
      exact step i (by omega)

/-- m is the multiplicity in P, p is the multiplicity in char(U).
R is z ↦ qα/conj(z), J is z ↦ α/conj(z), and s is z ↦ qz. -/
theorem reflection {X : Type} (s R J : X → X) (m p : X → Int)
    (invol : ∀ z, J (J z) = z)
    (r_eq : ∀ z, R z = s (J z))
    (r_s : ∀ z, R (s z) = J z)
    (diff : ∀ z, m z - m (s z) = p z - p (J z))
    (z : X) (orbit : Nat → X) (start : orbit 0 = z)
    (next : ∀ i, orbit (i+1) = s (orbit i))
    (terminal : ∃ k, m (orbit k) = 0 ∧ m (R (orbit k)) = 0) :
    m z = m (R z) := by
  obtain ⟨k, hk, hr⟩ := terminal
  have eqZero := recoverAtZero (fun i => m (orbit i))
    (fun i => m (R (orbit i))) k (hk.trans hr.symm) (by
      intro i _
      change m (orbit i) - m (orbit (i+1)) =
        m (R (orbit i)) - m (R (orbit (i+1)))
      rw [next i, r_s, r_eq]
      have h := diff (orbit i)
      have g := diff (J (orbit i))
      rw [invol] at g
      omega)
  simpa [start] using eqZero

/-- Root multiplicities cannot fall as one moves towards the middle of
a reflected string. Every entry therefore dominates the first. -/
theorem chainMultiplicity (m : Nat → Nat) (last : Nat)
    (mirror : ∀ i, i ≤ last → m i = m (last-i))
    (rise : ∀ i, i < last-i → m i ≤ m (i+1)) :
    ∀ i, i ≤ last → m 0 ≤ m i := by
  have left (t : Nat) (ht : t ≤ last-t) : m 0 ≤ m t := by
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih =>
      exact Nat.le_trans (ih (by omega)) (rise t (by omega))
  intro i hi
  by_cases h : i ≤ last-i
  · exact left i h
  · rw [mirror i hi]
    exact left _ (by omega)

#print axioms recoverAtZero
#print axioms reflection
#print axioms chainMultiplicity
end SphericalChain
