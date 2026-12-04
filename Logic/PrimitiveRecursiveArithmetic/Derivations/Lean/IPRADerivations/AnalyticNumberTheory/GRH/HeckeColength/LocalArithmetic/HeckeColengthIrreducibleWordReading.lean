import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthIrreducibleTestReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicDivisibilityReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.RuntimeDeterminantPermutationReading
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Correctness of the computed irreducible residue word

The original packet bit recognizes irreducibility of the decoded
monic polynomial. A finite field of the requested degree supplies
one passing word in the standard natural-number model.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthIrreducibleWordReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open PacketLanguage
open StandardArithmetic (eval_pw holds_le holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open RuntimeDeterminantPermutationReading (digits_of_list)
open HeckeColengthMonicArithmeticReading (residue_word_polynomial_coeff)
open HeckeColengthMonicTensorReading (residueMonicPolynomial)
open HeckeColengthMonicDivisibilityReading
open HeckeColengthIrreducibleSearch
open HeckeColengthIrreducibleTestReading (read_monic_irreducible_test)
open Polynomial
open scoped Polynomial

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ}

/-- Every monic prime-residue polynomial is exactly represented by
one bounded lower coefficient word. -/
theorem exists_monic_residue_word {p : ℕ} [Fact p.Prime] {F : (ZMod p)[X]} (hF : F.Monic) :
    ∃ W < p^F.natDegree, residueMonicPolynomial p F.natDegree W = F := by
  have prime : p.Prime := Fact.out
  let xs := List.ofFn (fun i : Fin F.natDegree ↦ (F.coeff i.val).val)
  have bounded : ∀ x ∈ xs, x < p := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ZMod.val_lt _
  let W := Nat.ofDigits p xs
  refine ⟨W, ?_, ?_⟩
  · simpa only [W, xs, List.length_ofFn] using Nat.ofDigits_lt_base_pow_length prime.one_lt bounded
  · ext i
    rw [residueMonicPolynomial, coeff_add, coeff_X_pow, residue_word_polynomial_coeff]
    rcases lt_trichotomy i F.natDegree with hi | rfl | hi
    · have h := digits_of_list p prime.one_lt xs i (by simpa only [xs, List.length_ofFn] using hi) bounded
      have read : (W / p^i) % p = (F.coeff i).val := h.trans (List.getElem_ofFn ..)
      rw [if_neg (ne_of_lt hi), if_pos hi, _root_.zero_add, read, ZMod.natCast_zmod_val]
    · rw [if_pos rfl, if_neg (Nat.lt_irrefl _), Nat.cast_zero, _root_.add_zero, hF.coeff_natDegree]
    · rw [if_neg (ne_of_gt hi), if_neg (not_lt_of_gt hi), Nat.cast_zero, _root_.zero_add,
        coeff_eq_zero_of_natDegree_lt hi]

/-- The packet recognizes exactly the irreducible monic polynomials
of positive degree over the actual prime residue field. -/
theorem monic_irreducible_bit_iff (p d W : PTm k) (e : Fin k → ℕ)
    [Fact (termValue p e).Prime] (hd : 0 < termValue d e)
    (hW : termValue W e < (termValue p e)^termValue d e) :
    termValue (monicIrreducibleBit p d W) e = 1 ↔
      Irreducible (residueMonicPolynomial (termValue p e) (termValue d e) (termValue W e)) := by
  let F := residueMonicPolynomial (termValue p e) (termValue d e) (termValue W e)
  have hF : F.Monic := residue_monic_polynomial_monic _ _
  have dim : F.natDegree = termValue d e := residue_monic_polynomial_natDegree _ _
  have neOne : F ≠ 1 := by
    intro eq
    rw [eq, natDegree_one] at dim
    omega
  rw [read_monic_irreducible_test p d W e hd, hF.irreducible_iff_natDegree]
  constructor
  · intro pass
    refine ⟨neOne, ?_⟩
    intro f g hf hg eq
    by_contra! allPos
    have dims := (hf.natDegree_mul hg).symm.trans (congrArg natDegree eq |>.trans dim)
    have low : f.natDegree-1 < termValue d e-1 := by omega
    let a : PTm k := num (f.natDegree-1)+num 1
    have da : termValue a e = f.natDegree := by
      simp only [a, StandardArithmetic.eval_add, eval_numeral]
      omega
    obtain ⟨A, hA, reprA⟩ := exists_monic_residue_word hf
    obtain ⟨B, hB, reprB⟩ := exists_monic_residue_word hg
    have degB : termValue d e-termValue a e = g.natDegree := by omega
    have proper : f.natDegree-1+1 = f.natDegree := by omega
    have passFactor := divides_of_monic_factor p a (num A) d W (num B) e (by omega)
      (by simpa only [eval_numeral, da] using hA) hW (by simpa only [eval_numeral, degB] using hB)
      (by
        rw [degB, da, eval_numeral, eval_numeral, reprA, reprB]
        exact eq.symm)
    exact Nat.zero_ne_one ((pass (f.natDegree-1) low A (by rw [proper]; exact hA)).symm.trans passFactor)
  · rintro ⟨_, irred⟩ t ht A hA
    let a : PTm k := num t+num 1
    let test := app PacketPolynomial.divides (five p a (num A) d W)
    have da : termValue a e = t+1 := by simp [a, StandardArithmetic.eval_add, eval_numeral]
    have upper : termValue test e ≤ 1 := by
      simpa only [show termValue (one : PTm k) e = 1 from eval_numeral 1 e] using
        (holds_le test one e).1 (naturalTerms_sound (divides_le_one (Γ := []) p a (num A) d W) e (by simp))
    by_contra! nonzero
    have yes : termValue test e = 1 := by
      change termValue test e ≠ 0 at nonzero
      omega
    obtain ⟨_, B, _, factored⟩ := monic_factor_of_divides p a (num A) d W e
      (by simpa only [da, eval_numeral] using hA) hW yes
    have choices := irred _ _ (residue_monic_polynomial_monic _ _) (residue_monic_polynomial_monic _ _)
      factored.symm
    simp only [residue_monic_polynomial_natDegree, da] at choices
    omega

/-- The computed word is in range and represents an irreducible monic
polynomial for every prime and positive degree in the standard model. -/
theorem first_monic_irreducible_word_reads (p d : PTm k) (e : Fin k → ℕ)
    [Fact (termValue p e).Prime] (hd : 0 < termValue d e) :
    let W := termValue (firstMonicIrreducibleWord p d) e
    W < (termValue p e)^termValue d e ∧
      Irreducible (residueMonicPolynomial (termValue p e) (termValue d e) W) := by
  let q := termValue p e
  let n := termValue d e
  let K := GaloisField q n
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod q) K
  have integral : IsIntegral (ZMod q) b.gen := b.isIntegral_gen
  let f := minpoly (ZMod q) b.gen
  have deg : f.natDegree = n := by
    rw [show f.natDegree = b.dim from b.natDegree_minpoly, ← b.finrank, GaloisField.finrank q hd.ne']
  obtain ⟨W, bounded, repr⟩ := exists_monic_residue_word (minpoly.monic integral)
  change W < q^f.natDegree at bounded
  change residueMonicPolynomial q f.natDegree W = f at repr
  have hw : termValue (num W : PTm k) e < q^n := by
    rw [eval_numeral, ← deg]
    exact bounded
  have yes : termValue (monicIrreducibleBit p d (num W)) e = 1 :=
    (monic_irreducible_bit_iff p d (num W) e hd hw).2 (by
      rw [eval_numeral]
      change Irreducible (residueMonicPolynomial q n W)
      rw [← deg, repr]
      exact minpoly.irreducible integral)
  let F := firstMonicIrreducibleWord p d
  let pass := monicIrreducibleBit p d (num W)
  let Δ := [pass ≐ one, lt (num W) (pw p d)]
  have hPass : naturalTerms.Holds (pass ≐ one) e := yes.trans (eval_numeral 1 e).symm
  have hBound := (holds_lt (num W) (pw p d) e).2 (by rw [eval_pw]; exact hw)
  have bound : termValue F e < q^n := by
    simpa only [eval_pw] using (holds_lt F (pw p d) e).1
      (naturalTerms_sound (first_monic_irreducible_word_of_witness (Γ := Δ) p d (num W)
        Prf.hyp0.wk Prf.hyp0) e (by simp [Δ, hPass, hBound]))
  have hFound := (holds_lt F (pw p d) e).2 (by rw [eval_pw]; exact bound)
  have read := naturalTerms_sound (first_monic_irreducible_word_passes (Γ := [lt F (pw p d)]) p d
    Prf.hyp0) e (by simp [hFound])
  exact ⟨bound, (monic_irreducible_bit_iff p d F e hd bound).1 (read.trans (eval_numeral 1 e))⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthIrreducibleWordReading
