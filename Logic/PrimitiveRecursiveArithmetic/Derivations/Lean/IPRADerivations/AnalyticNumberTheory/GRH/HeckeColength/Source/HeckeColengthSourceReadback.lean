import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthGeneratedReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthDepthSchedule

/-!
# Read the generated edge matrix under the original finite enumerations

The same residue packet gives the original edge formula once its
letter, transition, and class labels read the supplied source data.
The diagonal charge is generated from the exponent words.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSourceReadback

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width order originalCoordinate)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthGeneratedMatrix (sourceSchedules)
open HeckeColengthGeneratedMinor (generatedPacket)
open HeckeColengthGeneratedReading (read_generated_original_nested_sum)
open HeckeColengthDepthSchedule (computedDepths eval_computed_depths_at eval_depth_from_word)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ}

/-- The original-block digits of the generated packet give the source
entry after reindexing its edges and exponent vectors. The field
and slice readbacks are supplied for these actual finite schedules. -/
theorem read_generated_source_entry {K Edge Exponent Label : Type*}
    [CommRing K] [Fintype Edge] [Fintype Exponent] [DecidableEq Label]
    {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C E N p O Y S A B : PTm k)
    (cycle rank cut initial degree words : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ a b, basis a * basis b = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num a.val) (num b.val) (num l.val)) e) * basis l)
    (i j : Fin (termValue (order P) e))
    (edgeNumbering : Fin (termValue E e) ≃ Edge)
    (exponentNumbering : Fin (termValue N e) ≃ Exponent)
    (classLabel : Label ↪ ℕ) (origin : Edge → Label) (target : Label)
    (transition : Edge → K) (leftLetter rightLetter : Edge → Exponent → K)
    (sourcePrime : ℕ) (sourceWord : Exponent → ℕ) (sourceDepth : Exponent → ℕ)
    (hInitial : termValue initial e ≤ 1)
    (hPrime : termValue p e = sourcePrime)
    (hOrigin : ∀ b : Fin (termValue E e),
      termValue (entry (entry O (num i.val)) (num b.val)) e = classLabel (origin (edgeNumbering b)))
    (hTarget : termValue (entry Y (num j.val)) e = classLabel target)
    (hTransition : ∀ b : Fin (termValue E e),
      readResidueVector φ (entry (cell S (num i.val) (num j.val)) (num b.val)) (width P) basis =
        transition (edgeNumbering b))
    (hLeft : ∀ (b : Fin (termValue E e)) (t : Fin (termValue N e)),
      readResidueVector φ (entry (entry (cell A (num i.val) (num j.val)) (num b.val)) (num t.val))
        (width P) basis = leftLetter (edgeNumbering b) (exponentNumbering t))
    (hRight : ∀ (b : Fin (termValue E e)) (t : Fin (termValue N e)),
      readResidueVector φ (entry (entry (cell B (num i.val) (num j.val)) (num b.val)) (num t.val))
        (width P) basis = rightLetter (edgeNumbering b) (exponentNumbering t))
    (hWords : ∀ t : Fin (termValue N e), termValue (entry words (num t.val)) e = sourceWord (exponentNumbering t))
    (hDepth : ∀ β, sourceDepth β =
      ∑ s : Fin (termValue cycle e), ∑ b : Fin (termValue rank e),
        ((sourceWord β / (termValue degree e+2)^(b.val+termValue rank e*s.val)) % (termValue degree e+2)) *
          if (s.val % 2 = 0 ↔ termValue initial e = 1) ↔ termValue cut e ≤ b.val then 1 else 0) :
    let depth := computedDepths N cycle rank cut initial degree words
    let H := sourceSchedules E N p depth O Y S A B
    (∑ l : Fin (termValue (width P) e),
      φ (termValue (originalCoordinate (generatedPacket P C H) (num i.val) (num j.val) (num l.val)) e) *
        basis l) =
      ∑ b : Edge, if origin b = target then transition b *
        ∑ t : Exponent, φ sourcePrime ^ sourceDepth t * (leftLetter b t * rightLetter b t)
      else 0 := by
  dsimp only
  rw [read_generated_original_nested_sum φ C E N p _ O Y S A B hq basis hTable i j]
  have readDepth (t : Fin (termValue N e)) :
      termValue (entry (computedDepths N cycle rank cut initial degree words) (num t.val)) e =
        sourceDepth (exponentNumbering t) := by
    rw [eval_computed_depths_at _ _ _ _ _ _ _ e t, eval_depth_from_word _ _ _ _ _ _ e hInitial,
      hWords t, ← hDepth]
  simp_rw [hPrime, hOrigin, hTarget, classLabel.injective.eq_iff, hTransition, readDepth, hLeft, hRight]
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (edgeNumbering.sum_comp _)
  split_ifs
  · exact congrArg (fun x : K => transition (edgeNumbering b) * x)
      (exponentNumbering.sum_comp fun t =>
        φ sourcePrime ^ sourceDepth t * (leftLetter (edgeNumbering b) t * rightLetter (edgeNumbering b) t))
  · rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSourceReadback
