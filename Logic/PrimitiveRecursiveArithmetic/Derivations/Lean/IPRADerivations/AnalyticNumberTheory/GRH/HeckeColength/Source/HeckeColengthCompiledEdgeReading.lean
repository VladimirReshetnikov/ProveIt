import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthCompiledEdgeLetters
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthRetainedSourceReadback

/-!
# Read the exact edge contraction from the raw letter matrices

Use the same retained exponent order for the two compiled letter
slices and their depth weights. Only the original transition
vectors, origin labels and raw letter entry readbacks are needed.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCompiledEdgeReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq)
open HeckeColengthExponentWords (letterCount variableCount degree exponentCount exponentWords retainedDepths)
open HeckeColengthExponentReading
  (HomogeneousExponents exponentEquiv retained_word_eq_packed packed_exponent_word_digit)
open HeckeColengthDepthSchedule (eval_computed_depths_at eval_depth_from_word)
open HeckeColengthCompiledLetter (letterIndex compiledLetterEntry compiled_letter_entry_reads_prod)
open HeckeColengthCompiledEdgeLetters
  (leftLetterSlices rightLetterSlices left_letter_slice_at right_letter_slice_at edgeEntryFromRawLetters)
open HeckeColengthComputedEdge (computed_edge_entry_reads_sum)
open HeckeColengthRetainedSourceReadback (arrayDepth)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 470000

variable {k : ℕ}

/-- The product of the actual raw-letter symmetric coefficients. -/
noncomputable def letterValue {K : Type*} [CommRing K] {N d n : ℕ}
    (M : Fin N → Fin d → Fin d → K) (α β : HomogeneousExponents N d n) : K :=
  ∏ s : Fin N, MvPolynomial.coeff (letterIndex α s)
    (∏ c : Fin d, (∑ r : Fin d, MvPolynomial.C (M s r c) * MvPolynomial.X r)^β.val s c)

/-- Read the actual compiled edge entry from the lower residue input.
The native left factor has indices `(column exponent, contracted)`
and the right factor has indices `(contracted, row exponent)`. -/
theorem edge_entry_from_raw_letters_reads_sum {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C Q E O y S prime cut initial ML MR : PTm k)
    (hq : 0 < termValue (modulus P) e) (hd : 1 < termValue (variableCount Q) e)
    (hInitial : termValue initial e ≤ 1) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ a b, basis a * basis b = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num a.val) (num b.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1)
    (rowExp colExp : Fin (termValue (exponentCount Q) e))
    (leftRaw rightRaw : Fin (termValue E e) → Fin (termValue (letterCount Q) e) →
      Fin (termValue (variableCount Q) e) → Fin (termValue (variableCount Q) e) → K)
    (hLeft : ∀ b s r c, readResidueVector φ (cell (entry (entry ML (num b.val)) (num s.val))
      (num r.val) (num c.val)) (width P) basis = leftRaw b s r c)
    (hRight : ∀ b s r c, readResidueVector φ (cell (entry (entry MR (num b.val)) (num s.val))
      (num r.val) (num c.val)) (width P) basis = rightRaw b s r c) :
    readResidueVector φ (edgeEntryFromRawLetters P C Q E O y S prime cut initial ML MR
      (num rowExp.val) (num colExp.val)) (width P) basis =
      ∑ b : Fin (termValue E e),
        if termValue (entry O (num b.val)) e = termValue y e then
          readResidueVector φ (entry S (num b.val)) (width P) basis *
            ∑ t : Fin (termValue (exponentCount Q) e),
              φ (termValue prime e)^arrayDepth (termValue cut e) (termValue initial e) (exponentEquiv Q e t) *
                (letterValue (leftRaw b) (exponentEquiv Q e colExp) (exponentEquiv Q e t) *
                  letterValue (rightRaw b) (exponentEquiv Q e t) (exponentEquiv Q e rowExp))
        else 0 := by
  let wc := entry (exponentWords Q) (num colExp.val)
  let wr := entry (exponentWords Q) (num rowExp.val)
  have lRead (b : Fin (termValue E e)) (t : Fin (termValue (exponentCount Q) e)) :
      readResidueVector φ (entry (entry (leftLetterSlices P C Q E ML wc) (num b.val)) (num t.val))
        (width P) basis = letterValue (leftRaw b) (exponentEquiv Q e colExp) (exponentEquiv Q e t) := by
    let Δ := [lt (num t.val) (exponentCount Q), lt (num b.val) E]
    have hb := (holds_lt (num b.val) E e).2 (by simpa only [eval_numeral] using b.isLt)
    have ht := (holds_lt (num t.val) (exponentCount Q) e).2 (by simpa only [eval_numeral] using t.isLt)
    have h := naturalTerms_sound
      (left_letter_slice_at (Γ := Δ) P C Q E ML wc (num b.val) (num t.val) Prf.hyp0.wk Prf.hyp0)
      e (by simp [Δ, hb, ht])
    exact (read_residue_vector_of_value_eq φ (width P) basis h).trans
      (compiled_letter_entry_reads_prod φ _ _ _ _ _ hq hd basis hTable hUnit
        (exponentEquiv Q e colExp) (exponentEquiv Q e t) (retained_word_eq_packed Q e colExp)
        (retained_word_eq_packed Q e t) (leftRaw b) (hLeft b))
  have rRead (b : Fin (termValue E e)) (t : Fin (termValue (exponentCount Q) e)) :
      readResidueVector φ (entry (entry (rightLetterSlices P C Q E MR wr) (num b.val)) (num t.val))
        (width P) basis = letterValue (rightRaw b) (exponentEquiv Q e t) (exponentEquiv Q e rowExp) := by
    let Δ := [lt (num t.val) (exponentCount Q), lt (num b.val) E]
    have hb := (holds_lt (num b.val) E e).2 (by simpa only [eval_numeral] using b.isLt)
    have ht := (holds_lt (num t.val) (exponentCount Q) e).2 (by simpa only [eval_numeral] using t.isLt)
    have h := naturalTerms_sound
      (right_letter_slice_at (Γ := Δ) P C Q E MR wr (num b.val) (num t.val) Prf.hyp0.wk Prf.hyp0)
      e (by simp [Δ, hb, ht])
    exact (read_residue_vector_of_value_eq φ (width P) basis h).trans
      (compiled_letter_entry_reads_prod φ _ _ _ _ _ hq hd basis hTable hUnit
        (exponentEquiv Q e t) (exponentEquiv Q e rowExp) (retained_word_eq_packed Q e t)
        (retained_word_eq_packed Q e rowExp) (rightRaw b) (hRight b))
  have depth (t : Fin (termValue (exponentCount Q) e)) :
      termValue (entry (retainedDepths Q cut initial) (num t.val)) e =
        arrayDepth (termValue cut e) (termValue initial e) (exponentEquiv Q e t) := by
    unfold retainedDepths arrayDepth
    have read : termValue (entry (exponentWords Q) (num t.val)) e = _ := retained_word_eq_packed Q e t
    rw [eval_computed_depths_at _ _ _ _ _ _ _ e t, eval_depth_from_word _ _ _ _ _ _ e hInitial, read]
    simp_rw [packed_exponent_word_digit]
  unfold edgeEntryFromRawLetters
  rw [computed_edge_entry_reads_sum φ _ _ _ _ _ _ _ _ _ _ hq basis hTable]
  change (∑ b : Fin (termValue E e), _) = _
  simp_rw [← show wc = entry (exponentWords Q) (num colExp.val) from rfl,
    ← show wr = entry (exponentWords Q) (num rowExp.val) from rfl,
    lRead, rRead, depth]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCompiledEdgeReading
