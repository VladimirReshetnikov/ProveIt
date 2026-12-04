import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWordLift
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensorReading

/-!
# Use the prescribed relation in the generated multiplication tensor

At prime-power precision, the relation realizes the natural
coefficients of the selected prime-field word in their original order.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrescribedMonicReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open StandardArithmetic (eval_pw holds_le holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthPackedMinor (modulus width read_digit)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt prescribed_monic_word_digit_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicArithmeticReading (residue_word_polynomial_coeff)
open HeckeColengthMonicTensorReading (residueMonicPolynomial monic_product_table_reads_powers)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open Polynomial
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 460000

variable {k : ℕ}

/-- The chosen monic word at precision `p^h` occupies its exact
number of lower coefficient positions. -/
theorem prescribed_monic_word_bound (p h d : PTm k) (e : Fin k → ℕ)
    (hp : 1 < termValue p e) :
    termValue (prescribedMonicWord p h d) e < ((termValue p e)^termValue h e)^termValue d e := by
  let q := pw p h
  let W := prescribedMonicWord p h d
  have hq := (holds_le one q e).2 (by
    rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e, eval_pw]
    exact pow_pos (Nat.zero_lt_of_lt hp) _)
  have bound := naturalTerms_sound
    (lift_monic_word_lt (Γ := [le one q]) p q d (firstMonicIrreducibleWord p d) Prf.hyp0) e
    (by simp [hq])
  simpa only [q, eval_pw] using (holds_lt W (pw q d) e).1 bound

/-- The residue polynomial used by the object computation has the
same natural coefficients as the selected word modulo the prime. -/
theorem prescribed_monic_word_polynomial (p h d : PTm k) (e : Fin k → ℕ)
    (hp : 1 < termValue p e) (hh : 0 < termValue h e) :
    let q := (termValue p e)^termValue h e
    let W := termValue (firstMonicIrreducibleWord p d) e
    residueMonicPolynomial q (termValue d e) (termValue (prescribedMonicWord p h d) e) =
      Polynomial.X^(termValue d e) + ∑ i ∈ Finset.range (termValue d e),
        monomial i (((W / (termValue p e)^i) % termValue p e : ℕ) : ZMod q) := by
  dsimp only
  let q := pw p h
  let W := prescribedMonicWord p h d
  let P := firstMonicIrreducibleWord p d
  have positive : 0 < termValue q e := by rw [eval_pw]; exact pow_pos (Nat.zero_lt_of_lt hp) _
  have pLive := (holds_le one p e).2 (by
    rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]
    exact Nat.zero_lt_of_lt hp)
  have hLive := (holds_le one h e).2 (by
    rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]
    exact hh)
  unfold residueMonicPolynomial
  congr 1
  ext i
  rw [residue_word_polynomial_coeff]
  classical
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  by_cases hi : i < termValue d e
  · have iLive := (holds_lt (num i) d e).2 (by simpa only [eval_numeral] using hi)
    let Δ := [lt (num i) d, le one h, le one p]
    have ex := naturalTerms_sound (prescribed_monic_word_digit_at (Γ := Δ) p h d (num i)
      Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0) e (by simp [Δ, pLive, hLive, iLive])
    change termValue (digit q W (num i)) e = termValue (digit p P (num i)) e at ex
    rw [read_digit q W (num i) e positive, read_digit p P (num i) e (by omega), eval_pw, eval_numeral] at ex
    simp only [if_pos hi, ex, W, P]
  · simp [hi]

/-- The actual generated tensor reads as multiplication of powers of
a root of the prescribed polynomial, in the same residue algebra. -/
theorem prescribed_monic_tensor_reads_powers {K : Type*} [CommRing K] {P h p : PTm k}
    {e : Fin k → ℕ} (φ : ZMod (termValue (modulus P) e) →+* K) (a : K)
    (hp : 1 < termValue p e) (hh : 0 < termValue h e)
    (precision : termValue (modulus P) e = (termValue p e)^termValue h e)
    (hRoot : Polynomial.eval₂ φ a
      (Polynomial.X^(termValue (width P) e) + ∑ i ∈ Finset.range (termValue (width P) e),
        monomial i (((termValue (firstMonicIrreducibleWord p (width P)) e /
          (termValue p e)^i) % termValue p e : ℕ) : ZMod (termValue (modulus P) e))) = 0)
    (i j : Fin (termValue (width P) e)) :
    let C := monicProductWord (modulus P) (width P) (prescribedMonicWord p h (width P))
    a^i.val * a^j.val = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) *
        a^l.val := by
  have qLive : 1 < termValue (modulus P) e := by
    rw [precision]
    exact Nat.one_lt_pow hh.ne' hp
  have relation : residueMonicPolynomial (termValue (modulus P) e) (termValue (width P) e)
      (termValue (prescribedMonicWord p h (width P)) e) =
      (Polynomial.X^(termValue (width P) e) + ∑ i ∈ Finset.range (termValue (width P) e),
        monomial i (((termValue (firstMonicIrreducibleWord p (width P)) e /
          (termValue p e)^i) % termValue p e : ℕ) : ZMod (termValue (modulus P) e))) := by
    rw [precision]
    exact prescribed_monic_word_polynomial p h (width P) e hp hh
  apply monic_product_table_reads_powers φ (prescribedMonicWord p h (width P)) a qLive
  · rw [precision]
    exact prescribed_monic_word_bound p h (width P) e hp
  · rwa [relation]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrescribedMonicReading
