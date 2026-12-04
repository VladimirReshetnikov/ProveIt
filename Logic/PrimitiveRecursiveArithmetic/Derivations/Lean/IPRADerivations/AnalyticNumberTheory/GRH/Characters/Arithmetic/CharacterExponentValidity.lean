import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootObservation

/-!
# Numeric recognition of nonprincipal Dirichlet characters

Digit zero denotes a vanishing value. Positive digits denote successive
powers of the canonical root of unity. A finite set of integer checks
characterizes exactly the exponent vectors of nonprincipal characters.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterExponentValidity

open DirichletCharacter
open CharacterRootObservation (rootValue)

noncomputable def digitValue (h d : ℕ) : ℂ := if d = 0 then 0 else rootValue h (d-1)

def digitMul (h a b : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0 else 1+((a-1)+(b-1))%h

/-- The finite arithmetic rules for a nonprincipal exponent vector. -/
structure Valid (q h : ℕ) (d : ℕ → ℕ) : Prop where
  one : d (1%q) = 1
  support : ∀ i < q, 0 < d i ↔ i.Coprime q
  mul : ∀ i < q, ∀ j < q, d ((i*j)%q) = digitMul h (d i) (d j)
  nonprincipal : ∃ i < q, 1 < d i

private theorem rootValue_eq_pow (h r : ℕ) :
    rootValue h r = (Complex.exp (2 * Real.pi * Complex.I / h))^r := by
  rw [rootValue,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

@[simp] theorem digitValue_zero (h : ℕ) : digitValue h 0 = 0 := by simp [digitValue]

@[simp] theorem digitValue_one (h : ℕ) : digitValue h 1 = 1 := by
  simp [digitValue,rootValue_eq_pow]

theorem digitValue_ne_zero {h d : ℕ} : digitValue h d ≠ 0 ↔ 0 < d := by
  cases d with
  | zero => simp
  | succ k => simp [digitValue,rootValue,Complex.exp_ne_zero]

theorem digitValue_inj {h a b : ℕ} (hh : 0 < h) (ha : a ≤ h) (hb : b ≤ h)
    (he : digitValue h a = digitValue h b) : a = b := by
  by_cases ha₀ : a = 0
  · subst a
    rw [digitValue_zero,eq_comm] at he
    exact (Nat.eq_zero_of_not_pos (fun hp => (digitValue_ne_zero.2 hp) he)).symm
  by_cases hb₀ : b = 0
  · subst b
    exact False.elim ((digitValue_ne_zero.2 (Nat.pos_of_ne_zero ha₀)) (by simpa using he))
  rw [digitValue,if_neg ha₀,digitValue,if_neg hb₀,rootValue_eq_pow,rootValue_eq_pow] at he
  have h := (Complex.isPrimitiveRoot_exp h hh.ne').pow_inj (by omega : a-1 < h)
    (by omega : b-1 < h) he
  omega

theorem digitMul_le {h a b : ℕ} (hh : 0 < h) : digitMul h a b ≤ h := by
  unfold digitMul
  split_ifs
  · exact Nat.zero_le _
  · have h := Nat.mod_lt ((a-1)+(b-1)) hh
    omega

theorem digitValue_mul {h a b : ℕ} (hh : 0 < h) :
    digitValue h (digitMul h a b) = digitValue h a*digitValue h b := by
  by_cases ha₀ : a = 0
  · simp [ha₀,digitMul]
  by_cases hb₀ : b = 0
  · simp [hb₀,digitMul]
  have hm : 1+((a-1)+(b-1))%h ≠ 0 := by omega
  rw [digitMul,if_neg (not_or_intro ha₀ hb₀),digitValue,if_neg hm,digitValue,if_neg ha₀,
    digitValue,if_neg hb₀,rootValue_eq_pow,rootValue_eq_pow,rootValue_eq_pow,← pow_add]
  let ζ := Complex.exp (2 * Real.pi * Complex.I / h)
  have ho : h = orderOf ζ := (Complex.isPrimitiveRoot_exp h hh.ne').eq_orderOf
  change ζ^(1+((a-1)+(b-1))%h-1) = ζ^((a-1)+(b-1))
  rw [Nat.add_sub_cancel_left,ho,pow_mod_orderOf]

/-- A valid digit vector denotes an actual Dirichlet character of its original modulus. -/
noncomputable def character {q h : ℕ} [NeZero q] (d : ℕ → ℕ) (hh : 0 < h)
    (hd : Valid q h d) : DirichletCharacter ℂ q where
  toFun a := digitValue h (d a.val)
  map_one' := by rw [ZMod.val_one_eq_one_mod,hd.one,digitValue_one]
  map_mul' a b := by
    rw [ZMod.val_mul,hd.mul _ a.val_lt _ b.val_lt,digitValue_mul hh]
  map_nonunit' a ha := by
    have hg : ¬a.val.Coprime q := by
      intro h
      apply ha
      rw [← a.natCast_zmod_val]
      exact (ZMod.isUnit_iff_coprime a.val q).2 h
    rw [Nat.eq_zero_of_not_pos (fun hp => hg ((hd.support _ a.val_lt).1 hp)),digitValue_zero]

theorem character_apply_digit {q h : ℕ} [NeZero q] (d : ℕ → ℕ) (hh : 0 < h)
    (hd : Valid q h d) {i : ℕ} (hi : i < q) : character d hh hd (i : ℕ) = digitValue h (d i) := by
  change digitValue h (d ((i : ℕ) : ZMod q).val) = _
  rw [ZMod.val_natCast_of_lt hi]

theorem character_ne_one {q h : ℕ} [NeZero q] (d : ℕ → ℕ) (hh : 0 < h)
    (hd : Valid q h d) (hr : ∀ i < q, d i ≤ h) : character d hh hd ≠ 1 := by
  obtain ⟨i,hi,hi₁⟩ := hd.nonprincipal
  have hu := (ZMod.isUnit_iff_coprime i q).2 ((hd.support i hi).1 (by omega))
  intro he
  have h : digitValue h (d i) = digitValue h 1 := by
    rw [← character_apply_digit d hh hd hi,he,MulChar.one_apply hu,digitValue_one]
  exact (Nat.ne_of_gt hi₁) (digitValue_inj hh (hr i hi) hh h)

/-- Every bounded exponent vector matching a nonprincipal character
satisfies the finite arithmetic tests. -/
theorem valid_of_reading {q h : ℕ} [NeZero q] (d : ℕ → ℕ) (hh : 0 < h)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hr : ∀ i < q, d i ≤ h) (he : ∀ i < q, χ (i : ℕ) = digitValue h (d i)) :
    Valid q h d := by
  have hq := NeZero.pos q
  refine ⟨?_,?_,?_,?_⟩
  · apply digitValue_inj hh (hr _ (Nat.mod_lt _ hq)) hh
    rw [← he _ (Nat.mod_lt _ hq),ZMod.natCast_mod,Nat.cast_one,χ.map_one,digitValue_one]
  · intro i hi
    rw [← digitValue_ne_zero,← he _ hi,MulChar.apply_ne_zero_iff,ZMod.isUnit_iff_coprime]
  · intro i hi j hj
    apply digitValue_inj hh (hr _ (Nat.mod_lt _ hq)) (digitMul_le hh)
    rw [← he _ (Nat.mod_lt _ hq),ZMod.natCast_mod,Nat.cast_mul,map_mul χ,he _ hi,he _ hj,digitValue_mul hh]
  · by_contra! hn
    apply hχ
    apply DFunLike.ext
    intro a
    rw [← a.natCast_zmod_val,he _ a.val_lt]
    by_cases hu : IsUnit (a.val : ZMod q)
    · have hd := (digitValue_ne_zero (h := h)).1 (by rw [← he _ a.val_lt]; exact MulChar.apply_ne_zero_iff.2 hu)
      have hs : d a.val = 1 := by have := hn a.val a.val_lt; omega
      rw [hs,digitValue_one,MulChar.one_apply hu]
    · have h := MulChar.map_nonunit χ hu
      rw [← he _ a.val_lt,h,MulChar.map_nonunit _ hu]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterExponentValidity
