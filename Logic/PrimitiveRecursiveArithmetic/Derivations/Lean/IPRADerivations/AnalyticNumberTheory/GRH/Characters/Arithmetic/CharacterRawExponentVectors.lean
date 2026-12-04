import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootObservation

/-!
# Raw integer exponent vectors for Dirichlet characters

A base-`(φ(q) + 1)` vector stores one digit per residue. A zero digit
encodes a zero character value, and a positive digit is one plus the
corresponding root-of-unity exponent.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRawExponentVectors

open CharacterRootObservation (rootValue exists_root_exponent)

/-- Encode the first coordinate as the least significant digit. -/
def encodeRaw (base : ℕ) : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, d => d 0 + base * encodeRaw base (fun i : Fin n => d i.succ)

/-- The encoded vector has the prescribed width and quotient-remainder
digits, for any positive base and any vector of allowed digits. -/
theorem encodeRaw_spec {base n : ℕ} (hb : 0 < base) (d : Fin n → ℕ)
    (hd : ∀ i, d i < base) :
    encodeRaw base d < base ^ n ∧
      ∀ i : Fin n, encodeRaw base d / base ^ i.val % base = d i := by
  induction n with
  | zero =>
      exact ⟨by simp [encodeRaw], fun i => i.elim0⟩
  | succ n ih =>
      let t := encodeRaw base (fun i : Fin n => d i.succ)
      obtain ⟨ht, hread⟩ := ih (fun i => d i.succ) (fun i => hd i.succ)
      have code : encodeRaw base d = d 0 + base * t := rfl
      rw [code]
      constructor
      · calc
          d 0 + base * t < base + base * t := Nat.add_lt_add_right (hd 0) _
          _ = base * (t + 1) := by ring
          _ ≤ base * base ^ n := Nat.mul_le_mul_left base ht
          _ = base ^ (n + 1) := (_root_.pow_succ' base n).symm
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (hd 0)
        · simp only [Fin.val_succ, _root_.pow_succ', ← Nat.div_div_eq_div_mul]
          rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hd 0), Nat.zero_add]
          exact hread j

theorem exists_raw_digits {base n : ℕ} (hb : 0 < base) (d : Fin n → ℕ)
    (hd : ∀ i, d i < base) :
    ∃ raw < base ^ n, ∀ i : Fin n, raw / base ^ i.val % base = d i :=
  ⟨encodeRaw base d, (encodeRaw_spec hb d hd).1, (encodeRaw_spec hb d hd).2⟩

/-- Every Dirichlet character has a raw exponent vector of the
fixed width for its modulus. -/
theorem exists_raw_character_exponents {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ raw < (q.totient + 1) ^ q, ∀ i < q,
      let d := raw / (q.totient + 1) ^ i % (q.totient + 1)
      (d = 0 ∧ χ (i : ℕ) = 0) ∨
        (0 < d ∧ d ≤ q.totient ∧ χ (i : ℕ) = rootValue q.totient (d - 1)) := by
  classical
  let digit (i : Fin q) : ℕ := if hu : IsUnit (i.val : ZMod q) then
    Classical.choose (exists_root_exponent χ hu) + 1 else 0
  have hwidth (i : Fin q) : digit i < q.totient + 1 := by
    by_cases hu : IsUnit (i.val : ZMod q)
    · simpa only [digit, dif_pos hu] using
        Nat.succ_lt_succ (Classical.choose_spec (exists_root_exponent χ hu)).1
    · simp [digit, hu]
  obtain ⟨raw, hraw, hd⟩ := exists_raw_digits (Nat.succ_pos q.totient) digit hwidth
  refine ⟨raw, hraw, fun i hi => ?_⟩
  have hread := hd ⟨i, hi⟩
  dsimp only at hread ⊢
  rw [hread]
  by_cases hu : IsUnit (i : ZMod q)
  · let j := Classical.choose (exists_root_exponent χ hu)
    have hj := Classical.choose_spec (exists_root_exponent χ hu)
    refine Or.inr ⟨?_, ?_, ?_⟩
    · simpa only [digit, dif_pos hu] using Nat.succ_pos j
    · simpa only [digit, dif_pos hu] using Nat.succ_le_of_lt hj.1
    · simpa only [digit, dif_pos hu, Nat.add_sub_cancel] using hj.2
  · exact Or.inl ⟨dif_neg hu, MulChar.map_nonunit χ hu⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRawExponentVectors
