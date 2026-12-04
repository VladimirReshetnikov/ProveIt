import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthSymmetricPowerFromExponents
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthExponentReading

/-!
# Compile the original Frobenius letter product

At each original letter, read the two exponent blocks and compute
their symmetric-power coefficient from the raw matrix. The full
letter entry is the residue product of these literal coefficients.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCompiledLetter

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open HeckeColengthPackedMinor (modulus width unitWord read_digit)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthResidueAlgebra
  (readResidueVector read_residue_vector_of_value_eq productFold subst_productFold product_fold_reads_prod)
open HeckeColengthExponentWords (letterCount variableCount degree exponentDigit subst_exponentDigit)
open HeckeColengthExponentReading (HomogeneousExponents packedExponentWord packed_exponent_word_digit)
open HeckeColengthSymmetricPowerFromExponents
  (symmetricPowerFromExponents subst_symmetricPowerFromExponents symmetric_power_from_exponents_reads_coeff)
open StandardArithmetic (eval_eq_single holds_lt eval_succ eval_add eval_mul)
open StandardGaussianFiniteFolds (eval_numeral)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def exponentRowData (Q W s : PTm k) : PTm k := pairT Q (pairT W s)

ipra_subst exponentRowData [subst_pairT]

private def exponentRowBody : PTm 2 :=
  exponentDigit (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- The variable exponent sequence at one original Frobenius letter. -/
def letterExponentRow (Q W s : PTm k) : PTm k :=
  sequence exponentRowBody (variableCount Q) (exponentRowData Q W s)

ipra_subst letterExponentRow [subst_sequence, subst_exponentRowData, subst_fstT, subst_sndT]

theorem letter_exponent_row_at (Q W s b : PTm k) (hb : Γ ⊢[PRAAx] lt b (variableCount Q)) :
    Γ ⊢[PRAAx] entry (letterExponentRow Q W s) b ≐ exponentDigit Q W s b := by
  refine (sequence_decode exponentRowBody hb).eqTrans ?_
  simp only [exponentRowBody, exponentRowData, inst2, subst_exponentDigit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have ws := snd_pair (Γ := Γ) Q (pairT W s)
  ipra_congr (exponentDigit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair Q (pairT W s), (congrFst ws).eqTrans (fst_pair W s),
      (congrSnd ws).eqTrans (snd_pair W s), .eqRefl b]

/-- The generated exponent buffer reads exactly the original packed
homogeneous exponent array. -/
theorem read_letter_exponent_row (Q W : PTm k) (e : Fin k → ℕ)
    (A : HomogeneousExponents (termValue (letterCount Q) e) (termValue (variableCount Q) e)
      (termValue (degree Q) e)) (hW : termValue W e = packedExponentWord A)
    (s : Fin (termValue (letterCount Q) e)) (b : Fin (termValue (variableCount Q) e)) :
    termValue (entry (letterExponentRow Q W (num s.val)) (num b.val)) e = A.val s b := by
  have hb := (holds_lt (num b.val) (variableCount Q) e).2 (by simpa only [eval_numeral] using b.isLt)
  have base : 0 < termValue (succ (succ (degree Q))) e := by simp only [eval_succ]; omega
  rw [eval_eq_single e hb (letter_exponent_row_at Q W (num s.val) (num b.val) Prf.hyp0), exponentDigit,
    read_digit _ _ _ e base, eval_add, eval_mul, eval_numeral, eval_numeral, eval_succ, eval_succ, hW]
  exact packed_exponent_word_digit A s b

private def factorData (P C Q M A B : PTm k) : PTm k :=
  pairT (pairT P C) (pairT (pairT Q M) (pairT A B))

ipra_subst factorData [subst_pairT]

private def factorTerm (P C Q M A B s : PTm k) : PTm k :=
  symmetricPowerFromExponents P C (entry M s) (variableCount Q) (degree Q)
    (letterExponentRow Q A s) (letterExponentRow Q B s)

ipra_subst factorTerm [subst_symmetricPowerFromExponents, subst_letterExponentRow, subst_entry, subst_fstT, subst_sndT]

private def factorBody : PTm 2 :=
  factorTerm (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1))))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

private theorem factor_body_at (P C Q M A B s : PTm k) :
    Γ ⊢[PRAAx] inst2 factorBody s (factorData P C Q M A B) ≐ factorTerm P C Q M A B s := by
  simp only [factorBody, factorData, inst2, subst_factorTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT (pairT Q M) (pairT A B))
  have tail := snd_pair (Γ := Γ) (pairT P C) (pairT (pairT Q M) (pairT A B))
  have qm := (congrFst tail).eqTrans (fst_pair (pairT Q M) (pairT A B))
  have ab := (congrSnd tail).eqTrans (snd_pair (pairT Q M) (pairT A B))
  ipra_congr (factorTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [(congrFst pc).eqTrans (fst_pair P C), (congrSnd pc).eqTrans (snd_pair P C),
      (congrFst qm).eqTrans (fst_pair Q M), (congrSnd qm).eqTrans (snd_pair Q M),
      (congrFst ab).eqTrans (fst_pair A B), (congrSnd ab).eqTrans (snd_pair A B), .eqRefl s]

/-- Compute a full letter entry using only the raw letter matrices
and the original pair of monomial words. -/
def compiledLetterEntry (P C Q M A B : PTm k) : PTm k :=
  productFold factorBody (modulus P) (productTable P C) (width P)
    (residueWordVector (modulus P) (width P) (unitWord P)) (letterCount Q) (factorData P C Q M A B)

ipra_subst compiledLetterEntry [subst_productFold, subst_productTable, residueWordVector, subst_digitRows,
  subst_factorData, subst_fstT, subst_sndT]

/-- The source coefficient index for one letter, as a polynomial exponent. -/
noncomputable def letterIndex {N d n : ℕ} (A : HomogeneousExponents N d n) (s : Fin N) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (A.val s)

@[simp] theorem letterIndex_apply {N d n : ℕ} (A : HomogeneousExponents N d n) (s : Fin N) (b : Fin d) :
    letterIndex A s b = A.val s b := by simp [letterIndex]

/-- The literal computed residue product reads the same original
letter representation coefficient from the raw projected letter
matrices, with both exponent blocks read from their original words. -/
theorem compiled_letter_entry_reads_prod {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C Q M A B : PTm k)
    (hq : 0 < termValue (modulus P) e) (hd : 1 < termValue (variableCount Q) e)
    (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ a b, basis a * basis b = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num a.val) (num b.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1)
    (α β : HomogeneousExponents (termValue (letterCount Q) e) (termValue (variableCount Q) e)
      (termValue (degree Q) e))
    (hAlpha : termValue A e = packedExponentWord α) (hBeta : termValue B e = packedExponentWord β)
    (matrix : Fin (termValue (letterCount Q) e) → Fin (termValue (variableCount Q) e) →
      Fin (termValue (variableCount Q) e) → K)
    (hMatrix : ∀ s r c,
      readResidueVector φ (cell (entry M (num s.val)) (num r.val) (num c.val)) (width P) basis = matrix s r c) :
    readResidueVector φ (compiledLetterEntry P C Q M A B) (width P) basis =
      ∏ s : Fin (termValue (letterCount Q) e), MvPolynomial.coeff (letterIndex α s)
        (∏ c : Fin (termValue (variableCount Q) e),
          (∑ r : Fin (termValue (variableCount Q) e),
            MvPolynomial.C (matrix s r c) * MvPolynomial.X r)^β.val s c) := by
  unfold compiledLetterEntry
  rw [product_fold_reads_prod φ _ _ _ _ _ _ hq basis hTable hUnit, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [read_residue_vector_of_value_eq φ (width P) basis
    (StandardArithmetic.eval_eq e (factor_body_at P C Q M A B (num s.val))), factorTerm]
  have hInput : (∑ c : Fin (termValue (variableCount Q) e), letterIndex β s c) = termValue (degree Q) e := by
    simpa using β.prop s
  have hA (r : Fin (termValue (variableCount Q) e)) :
      termValue (entry (letterExponentRow Q A (num s.val)) (num r.val)) e = letterIndex α s r := by
    rw [letterIndex_apply]
    exact read_letter_exponent_row Q A e α hAlpha s r
  have hB (r : Fin (termValue (variableCount Q) e)) :
      termValue (entry (letterExponentRow Q B (num s.val)) (num r.val)) e = letterIndex β s r := by
    rw [letterIndex_apply]
    exact read_letter_exponent_row Q B e β hBeta s r
  simpa only [letterIndex_apply] using
    symmetric_power_from_exponents_reads_coeff φ _ _ _ _ _ _ hq hd basis hTable hUnit
      (matrix s) (letterIndex α s) (letterIndex β s) (hMatrix s) hA hB hInput

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCompiledLetter
