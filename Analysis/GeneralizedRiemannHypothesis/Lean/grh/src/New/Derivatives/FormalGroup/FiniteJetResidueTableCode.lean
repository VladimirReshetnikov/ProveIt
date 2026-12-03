import New.Derivatives.FormalGroup.FiniteJetResidueBasis
import Mathlib.Data.Nat.Digits.Defs

/-!
# A bounded word for the finite jet residue multiplication table

The integral basis supplies one natural residue modulo p^h for each
triple of basis indices. In row-major order these residues form one
base-p^h word with an explicit bound and exact digit readback.
-/

noncomputable section

namespace New

open Padic Module

variable {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    [Module.Finite ℚ_[p] L]

private def residueTableIndex (D : ℕ) :
    Fin D × Fin D × Fin D ≃ Fin (D*(D*D)) :=
  ((Equiv.refl (Fin D)).prodCongr finProdFinEquiv).trans finProdFinEquiv

private def residueTableDigits (h : ℕ) : List ℕ :=
  let D := finrank ℚ_[p] L
  List.ofFn fun k : Fin (D*(D*D)) =>
    let t := (residueTableIndex D).symm k
    (padicResidueProducts L h t.1 t.2.1 t.2.2).val

private theorem residueTableDigits_lt (h : ℕ) : ∀ a ∈ residueTableDigits L h, a < p^h := by
  have : NeZero (p^h) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact ZMod.val_lt _

/-- Pack the literal integral basis multiplication residues into one
word, with the third index varying fastest. -/
def padicResidueTableWord (h : ℕ) : ℕ := Nat.ofDigits (p^h) (residueTableDigits L h)

/-- An upper bound on the extension degree gives a corresponding
uniform upper bound on the natural table code. -/
theorem padicResidueTableWord_lt (h D : ℕ) (hh : 0 < h)
    (hD : finrank ℚ_[p] L ≤ D) : padicResidueTableWord L h < (p^h)^(D^3) := by
  have hBase : 1 < p^h := Nat.one_lt_pow hh.ne' (Fact.out : p.Prime).one_lt
  refine (Nat.ofDigits_lt_base_pow_length hBase (residueTableDigits_lt L h)).trans_le ?_
  apply Nat.pow_le_pow_right hBase.le
  simpa only [residueTableDigits, List.length_ofFn, pow_succ, pow_zero, one_mul, Nat.mul_assoc] using
    Nat.mul_le_mul hD (Nat.mul_le_mul hD hD)

private theorem baseDigit_eq_getElem {q : ℕ} (hq : 0 < q) (s : List ℕ)
    (hs : ∀ a ∈ s, a < q) (i : ℕ) (hi : i < s.length) :
    (Nat.ofDigits q s / q^i) % q = s[i] := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i hq s hs, List.drop_eq_getElem_cons hi, Nat.ofDigits_cons,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hs _ (List.getElem_mem hi))]

/-- The ordinary quotient/remainder readback recovers the exact marked
integral basis product residue. -/
theorem padicResidueTableWord_digit (h : ℕ)
    (i j k : Fin (finrank ℚ_[p] L)) :
    let t := residueTableIndex (finrank ℚ_[p] L) (i,j,k)
    (padicResidueTableWord L h / (p^h)^t.val) % p^h = (padicResidueProducts L h i j k).val := by
  let t := residueTableIndex (finrank ℚ_[p] L) (i,j,k)
  change (Nat.ofDigits (p^h) (residueTableDigits L h) / (p^h)^t.val) % p^h = _
  have ht : t.val < (residueTableDigits L h).length := by
    simpa only [residueTableDigits, List.length_ofFn] using t.isLt
  rw [baseDigit_eq_getElem (pow_pos (Fact.out : p.Prime).pos _) _ (residueTableDigits_lt L h) _ ht]
  simp only [residueTableDigits, List.getElem_ofFn]
  rw [show (⟨t.val, t.isLt⟩ : Fin _) = t from Fin.ext rfl]
  simp only [t, Equiv.symm_apply_apply]

end New

end
