import New.UpperBound.Divisibility.PadicResidueMonicPresentation
import Mathlib.Data.Nat.Digits.Defs

/-!
# Pack the actual monic relation and power-basis residue rows

The relation word omits the monic leading coefficient. All the raw
representatives use the same basis and the same base at the actual
prime-power precision.
-/

noncomputable section

namespace New

open Padic Polynomial
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 470000

variable {p : ℕ} [Fact p.Prime]

private def packCoordinates {m d : ℕ} (h : ℕ) (a : Fin m → Fin d → ZMod (p^h)) : List ℕ :=
  List.ofFn fun z : Fin (m*d) ↦
    let ij : Fin m × Fin d := finProdFinEquiv.symm z
    (a ij.1 ij.2).val

private theorem packCoordinates_lt {m d : ℕ} (h : ℕ) (a : Fin m → Fin d → ZMod (p^h)) :
    ∀ x ∈ packCoordinates h a, x < p^h := by
  have : NeZero (p^h) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  exact ZMod.val_lt _

private theorem packed_word_digit {m d : ℕ} (h : ℕ) (a : Fin m → Fin d → ZMod (p^h))
    (i : Fin m) (j : Fin d) :
    (Nat.ofDigits (p^h) (packCoordinates h a) / (p^h)^(j.val+d*i.val)) % p^h = (a i j).val := by
  let z : Fin (m*d) := finProdFinEquiv (i,j)
  have hz : z.val < (packCoordinates h a).length := by
    simpa only [packCoordinates, List.length_ofFn] using z.isLt
  change (Nat.ofDigits (p^h) (packCoordinates h a) / (p^h)^z.val) % p^h = _
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (pow_pos (Fact.out : p.Prime).pos _) _ (packCoordinates_lt h a),
    List.drop_eq_getElem_cons hz, Nat.ofDigits_cons, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (packCoordinates_lt h a _ (List.getElem_mem hz))]
  simp only [packCoordinates, List.getElem_ofFn]
  rw [show (⟨z.val, z.isLt⟩ : Fin (m*d)) = z from Fin.ext rfl]
  simp only [z, Equiv.symm_apply_apply]

private theorem packed_word_lt {m d : ℕ} (h : ℕ) (hh : 0 < h) (a : Fin m → Fin d → ZMod (p^h)) :
    Nat.ofDigits (p^h) (packCoordinates h a) < (p^h)^(m*d) := by
  have hb : 1 < p^h := Nat.one_lt_pow hh.ne' (Fact.out : p.Prime).one_lt
  simpa only [packCoordinates, List.length_ofFn] using
    Nat.ofDigits_lt_base_pow_length hb (packCoordinates_lt h a)

/-- The native lower coefficient word of the actual monic relation. -/
def padicMonicRelationWord (F : ℤ_[p][X]) (h : ℕ) : ℕ :=
  Nat.ofDigits (p^h) (packCoordinates h
    (fun (_ : Fin 1) (i : Fin F.natDegree) ↦ PadicInt.toZModPow h (F.coeff i.val)))

theorem padic_monic_relation_word_lt (F : ℤ_[p][X]) (h : ℕ) (hh : 0 < h) :
    padicMonicRelationWord F h < (p^h)^F.natDegree := by
  simpa only [padicMonicRelationWord, one_mul] using packed_word_lt h hh
    (fun (_ : Fin 1) (i : Fin F.natDegree) ↦ PadicInt.toZModPow h (F.coeff i.val))

/-- Add the monic leading term to the unpacked word to obtain the
coefficientwise reduction of the actual native relation. -/
theorem padic_monic_relation_word_polynomial (F : ℤ_[p][X]) (h : ℕ) (hF : F.Monic) :
    F.map (PadicInt.toZModPow h) =
      X^F.natDegree + ∑ i : Fin F.natDegree,
        monomial i.val (((padicMonicRelationWord F h / (p^h)^i.val) % p^h : ℕ) : ZMod (p^h)) := by
  have : NeZero (p^h) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  classical
  ext n
  rw [coeff_map, coeff_add, coeff_X_pow]
  simp_rw [finsetSum_coeff, coeff_monomial]
  rcases lt_trichotomy n F.natDegree with hn | rfl | hn
  · let i : Fin F.natDegree := ⟨n, hn⟩
    have read : (padicMonicRelationWord F h / (p^h)^n) % p^h = (PadicInt.toZModPow h (F.coeff n)).val := by
      simpa only [padicMonicRelationWord, i, Fin.val_zero, Nat.mul_zero, Nat.add_zero] using
        packed_word_digit h (fun (_ : Fin 1) (j : Fin F.natDegree) ↦ PadicInt.toZModPow h (F.coeff j.val)) 0 i
    rw [ite_eq_right (ne_of_lt hn), zero_add, Finset.sum_eq_single i]
    · change PadicInt.toZModPow h (F.coeff n) =
        if n = n then (((padicMonicRelationWord F h / (p^h)^n) % p^h : ℕ) : ZMod (p^h)) else 0
      rw [ite_eq_left rfl, read, ZMod.natCast_zmod_val]
    · intro j _ hj
      rw [ite_eq_right (fun eq ↦ hj (Fin.ext eq))]
    · simp
  · rw [coeff_natDegree, hF.leadingCoeff, map_one, ite_eq_left rfl, Finset.sum_eq_zero]
    · simp
    · intro i _
      rw [ite_eq_right i.isLt.ne]
  · rw [coeff_eq_zero_of_natDegree_lt hn, map_zero, ite_eq_right (ne_of_gt hn), Finset.sum_eq_zero]
    · simp
    · intro i _
      rw [ite_eq_right (i.isLt.trans hn).ne]

variable (L : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The raw coefficients are packed with the power-basis index
varying fastest, before the original edge contraction. -/
def padicMonicRawWord {F : ℤ_[p][X]} {m : ℕ}
    (r : IsAdjoinRootMonic (integralClosure ℤ_[p] L) F) (h : ℕ)
    (a : Fin m → integralClosure ℤ_[p] L) : ℕ :=
  Nat.ofDigits (p^h) (packCoordinates h (fun i j ↦ PadicInt.toZModPow h (r.basis.repr (a i) j)))

theorem padic_monic_raw_word_lt {F : ℤ_[p][X]} {m : ℕ}
    (r : IsAdjoinRootMonic (integralClosure ℤ_[p] L) F) (h : ℕ) (hh : 0 < h)
    (a : Fin m → integralClosure ℤ_[p] L) :
    padicMonicRawWord L r h a < (p^h)^(m*F.natDegree) :=
  packed_word_lt h hh _

/-- Each addressed word reads exactly the original local representative
in the quotient under the same monic generator. -/
theorem padic_monic_raw_word_read {F : ℤ_[p][X]} {m : ℕ}
    (r : IsAdjoinRootMonic (integralClosure ℤ_[p] L) F) (h : ℕ)
    (a : Fin m → integralClosure ℤ_[p] L) (i : Fin m) :
    let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
    Q (a i) = ∑ l : Fin F.natDegree, padicResidueQuotientScalar L h
      (((padicMonicRawWord L r h a / (p^h)^(l.val+F.natDegree*i.val)) % p^h : ℕ) : ZMod (p^h)) *
      Q r.root ^ l.val := by
  dsimp only
  have : NeZero (p^h) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [padicMonicRepresentative_expansion L r h (a i)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show (padicMonicRawWord L r h a / (p^h)^(l.val+F.natDegree*i.val)) % p^h =
    (PadicInt.toZModPow h (r.basis.repr (a i) l)).val from
    packed_word_digit h (fun j t ↦ PadicInt.toZModPow h (r.basis.repr (a j) t)) i l, ZMod.natCast_zmod_val]

/-- Read one row in the same power basis used by the packed source
word, with the basis index varying fastest. -/
def readPadicMonicWordRow (L : IntermediateField ℚ_[p] (PadicAlgCl p)) {F : ℤ_[p][X]}
    (r : IsAdjoinRootMonic (integralClosure ℤ_[p] L) F) (h W offset : ℕ) : PadicResidueQuotient L h :=
  ∑ j : Fin F.natDegree, padicResidueQuotientScalar L h
    ((((W / (p^h)^(j.val+offset)) % p^h) : ℕ) : ZMod (p^h)) *
    Ideal.Quotient.mk (padicResidueIdeal L h) r.root ^ j.val

theorem read_padic_monic_raw_word_row (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    {F : ℤ_[p][X]} {m : ℕ} (r : IsAdjoinRootMonic (integralClosure ℤ_[p] L) F) (h : ℕ)
    (a : Fin m → integralClosure ℤ_[p] L) (i : Fin m) :
    readPadicMonicWordRow L r h (padicMonicRawWord L r h a) (F.natDegree*i.val) =
      Ideal.Quotient.mk (padicResidueIdeal L h) (a i) :=
  (padic_monic_raw_word_read L r h a i).symm

end New

end
