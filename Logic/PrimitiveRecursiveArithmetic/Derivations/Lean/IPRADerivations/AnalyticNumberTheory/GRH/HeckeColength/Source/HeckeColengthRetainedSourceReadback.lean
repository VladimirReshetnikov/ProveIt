import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthSourceReadback
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthExponentReading

/-!
# The generated edge entry in its computed exponent order

The actual retained enumeration supplies the exponent words, count
and order used by both letter slices. Compute all of the depth weights
from that same order and its initial parity and parahoric cut.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRetainedSourceReadback

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width order originalCoordinate)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthGeneratedMatrix (sourceSchedules)
open HeckeColengthGeneratedMinor (generatedPacket)
open HeckeColengthSourceReadback (read_generated_source_entry)
open HeckeColengthExponentWords
  (letterCount variableCount degree exponentCount exponentWords retainedDepths)
open HeckeColengthExponentReading
  (HomogeneousExponents exponentEquiv packedExponentWord packed_exponent_word_digit retained_word_eq_packed)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 440000

variable {k : ℕ}

/-- The native deep-coordinate sum on a homogeneous exponent array. -/
def arrayDepth {N K n : ℕ} (cut initial : ℕ) (A : HomogeneousExponents N K n) : ℕ :=
  ∑ s : Fin N, ∑ b : Fin K, A.val s b *
    if (s.val % 2 = 0 ↔ initial = 1) ↔ cut ≤ b.val then 1 else 0

/-- Use the actual same retained indexing of exponent vectors for
both letter slices. The computed depth schedule reaches the actual
packed word with no separate exponent or depth readback premise. -/
theorem read_generated_retained_source_entry {K Edge Label : Type*}
    [CommRing K] [Fintype Edge] [DecidableEq Label] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C E p O Y S A B Q cut initial : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ a b, basis a * basis b = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num a.val) (num b.val) (num l.val)) e) * basis l)
    (i j : Fin (termValue (order P) e))
    (edgeNumbering : Fin (termValue E e) ≃ Edge)
    (label : Label ↪ ℕ) (origin : Edge → Label) (target : Label) (transition : Edge → K)
    (leftLetter rightLetter : Edge →
      HomogeneousExponents (termValue (letterCount Q) e) (termValue (variableCount Q) e)
        (termValue (degree Q) e) → K)
    (hInitial : termValue initial e ≤ 1)
    (hOrigin : ∀ b : Fin (termValue E e),
      termValue (entry (entry O (num i.val)) (num b.val)) e = label (origin (edgeNumbering b)))
    (hTarget : termValue (entry Y (num j.val)) e = label target)
    (hTransition : ∀ b : Fin (termValue E e),
      readResidueVector φ (entry (cell S (num i.val) (num j.val)) (num b.val)) (width P) basis =
        transition (edgeNumbering b))
    (hLeft : ∀ (b : Fin (termValue E e)) (t : Fin (termValue (exponentCount Q) e)),
      readResidueVector φ (entry (entry (cell A (num i.val) (num j.val)) (num b.val)) (num t.val))
        (width P) basis = leftLetter (edgeNumbering b) (exponentEquiv Q e t))
    (hRight : ∀ (b : Fin (termValue E e)) (t : Fin (termValue (exponentCount Q) e)),
      readResidueVector φ (entry (entry (cell B (num i.val) (num j.val)) (num b.val)) (num t.val))
        (width P) basis = rightLetter (edgeNumbering b) (exponentEquiv Q e t)) :
    let H := sourceSchedules E (exponentCount Q) p (retainedDepths Q cut initial) O Y S A B
    let enum := exponentEquiv Q e
    letI := Fintype.ofEquiv _ enum
    (∑ l : Fin (termValue (width P) e),
      φ (termValue (originalCoordinate (generatedPacket P C H) (num i.val) (num j.val) (num l.val)) e) *
        basis l) =
      ∑ b : Edge, if origin b = target then transition b *
        ∑ t, φ (termValue p e) ^ arrayDepth (termValue cut e) (termValue initial e) t *
          (leftLetter b t * rightLetter b t)
      else 0 := by
  letI : Fintype (HomogeneousExponents (termValue (letterCount Q) e)
      (termValue (variableCount Q) e) (termValue (degree Q) e)) := Fintype.ofEquiv _ (exponentEquiv Q e)
  dsimp only
  apply read_generated_source_entry φ C E (exponentCount Q) p O Y S A B (letterCount Q) (variableCount Q) cut
    initial (degree Q) (exponentWords Q) hq basis hTable i j edgeNumbering (exponentEquiv Q e)
    label origin target transition leftLetter rightLetter (termValue p e) packedExponentWord
    (arrayDepth (termValue cut e) (termValue initial e))
    hInitial rfl hOrigin hTarget hTransition hLeft hRight (retained_word_eq_packed Q e)
  intro t
  unfold arrayDepth
  simp_rw [packed_exponent_word_digit]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRetainedSourceReadback
