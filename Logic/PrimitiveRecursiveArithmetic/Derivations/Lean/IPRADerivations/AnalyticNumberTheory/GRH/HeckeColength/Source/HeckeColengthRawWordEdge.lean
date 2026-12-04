import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthCompiledEdgeReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthRawSchedules

/-!
# The edge entry computed from one native raw residue word

The addresses select the original transition and the two raw letter
families. The same common word supplies all their coefficients
before computing the symmetric powers, depth and edge contraction.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRawWordEdge

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (eval_eq_single holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq)
open HeckeColengthExponentWords (letterCount variableCount exponentCount)
open HeckeColengthExponentReading (exponentEquiv)
open HeckeColengthRawResidueInput (read_raw_input_vector)
open HeckeColengthRawSchedules
  (rawInputEdgeLetters subst_rawInputEdgeLetters rawInputTransitions subst_rawInputTransitions
    read_raw_edge_letter_coordinate raw_input_transition_at)
open HeckeColengthCompiledEdgeLetters (edgeEntryFromRawLetters subst_edgeEntryFromRawLetters)
open HeckeColengthCompiledEdgeReading (letterValue edge_entry_from_raw_letters_reads_sum)
open HeckeColengthRetainedSourceReadback (arrayDepth)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 470000

variable {k : ℕ}

/-- The original standard reconstruction of one addressed raw basis
row in the common prime-power quotient. -/
def readRawRow {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (W a : PTm k)
    (basis : Fin (termValue (width P) e) → K) : K :=
  ∑ l : Fin (termValue (width P) e),
    φ (((termValue W e / (termValue (modulus P) e)^(l.val+termValue (width P) e*termValue a e)) %
      termValue (modulus P) e : ℕ) : ZMod (termValue (modulus P) e)) * basis l

/-- Compute one original edge entry from a single raw word and the
addressed transition and raw letter schedules. -/
def edgeEntryFromRawWord (P C Q E O y prime cut initial W T A B rowExp colExp : PTm k) : PTm k :=
  edgeEntryFromRawLetters P C Q E O y (rawInputTransitions P W E T) prime cut initial
    (rawInputEdgeLetters P W E (letterCount Q) (variableCount Q) A)
    (rawInputEdgeLetters P W E (letterCount Q) (variableCount Q) B) rowExp colExp

ipra_subst edgeEntryFromRawWord [subst_edgeEntryFromRawLetters, subst_rawInputTransitions,
  subst_rawInputEdgeLetters, subst_fstT, subst_sndT]

/-- Read the raw-word edge computation directly in terms of its
original coefficient addresses. The same finite basis is used in
all raw rows and in the output. -/
theorem edge_entry_from_raw_word_reads_sum {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C Q E O y prime cut initial W T A B : PTm k)
    (hq : 0 < termValue (modulus P) e) (hd : 1 < termValue (variableCount Q) e)
    (hInitial : termValue initial e ≤ 1) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ a b, basis a * basis b = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num a.val) (num b.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1)
    (rowExp colExp : Fin (termValue (exponentCount Q) e)) :
    let raw := fun I (b : Fin (termValue E e)) (s : Fin (termValue (letterCount Q) e))
        (r c : Fin (termValue (variableCount Q) e)) =>
      readRawRow φ W (cell (entry (entry I (num b.val)) (num s.val)) (num r.val) (num c.val)) basis
    readResidueVector φ (edgeEntryFromRawWord P C Q E O y prime cut initial W T A B
      (num rowExp.val) (num colExp.val)) (width P) basis =
      ∑ b : Fin (termValue E e),
        if termValue (entry O (num b.val)) e = termValue y e then
          readRawRow φ W (entry T (num b.val)) basis *
            ∑ t : Fin (termValue (exponentCount Q) e),
              φ (termValue prime e)^arrayDepth (termValue cut e) (termValue initial e) (exponentEquiv Q e t) *
                (letterValue (raw A b) (exponentEquiv Q e colExp) (exponentEquiv Q e t) *
                  letterValue (raw B b) (exponentEquiv Q e t) (exponentEquiv Q e rowExp))
        else 0 := by
  let raw := fun I (b : Fin (termValue E e)) (s : Fin (termValue (letterCount Q) e))
      (r c : Fin (termValue (variableCount Q) e)) =>
    readRawRow φ W (cell (entry (entry I (num b.val)) (num s.val)) (num r.val) (num c.val)) basis
  have readLetter (I : PTm k) (b : Fin (termValue E e)) (s : Fin (termValue (letterCount Q) e))
      (r c : Fin (termValue (variableCount Q) e)) :
      readResidueVector φ (cell (entry (entry (rawInputEdgeLetters P W E (letterCount Q)
        (variableCount Q) I) (num b.val)) (num s.val)) (num r.val) (num c.val)) (width P) basis =
          raw I b s r c := by
    unfold readResidueVector
    dsimp only [raw, readRawRow]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [read_raw_edge_letter_coordinate P W E (letterCount Q) (variableCount Q) I e hq b s r c l]
  have readTransition (b : Fin (termValue E e)) :
      readResidueVector φ (entry (rawInputTransitions P W E T) (num b.val)) (width P) basis =
        readRawRow φ W (entry T (num b.val)) basis := by
    have hb := (holds_lt (num b.val) E e).2 (by simpa only [eval_numeral] using b.isLt)
    rw [read_residue_vector_of_value_eq φ (width P) basis
      (eval_eq_single e hb (raw_input_transition_at P W E T (num b.val) Prf.hyp0))]
    unfold readResidueVector readRawRow
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [read_raw_input_vector P W (entry T (num b.val)) e hq l]
  dsimp only
  unfold edgeEntryFromRawWord
  rw [edge_entry_from_raw_letters_reads_sum φ _ _ _ _ _ _ _ _ _ _ _ hq hd hInitial basis hTable hUnit
    rowExp colExp (raw A) (raw B) (readLetter A) (readLetter B)]
  simp_rw [readTransition, raw]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRawWordEdge
