import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthRawWordEdge
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthRawAddressWords

/-!
# The raw edge contraction uses the arithmetic source addresses

The row class and two transition indices determine all addresses of
each original edge contribution. The only remaining edge schedule
is the original map sending each outgoing edge to its origin class.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMixedRadixRawEdge

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (eval_add eval_mul)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthExponentWords (letterCount variableCount exponentCount)
open HeckeColengthExponentReading (exponentEquiv)
open HeckeColengthCompiledEdgeReading (letterValue)
open HeckeColengthRetainedSourceReadback (arrayDepth)
open HeckeColengthRawWordEdge
  (readRawRow edgeEntryFromRawWord subst_edgeEntryFromRawWord edge_entry_from_raw_word_reads_sum)
open HeckeColengthRawAddressWords
  (edgeLetterAddresses subst_edgeLetterAddresses edgeTransitionAddresses subst_edgeTransitionAddresses
    read_edge_letter_address read_edge_transition_address)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 520000

variable {k : ℕ}

private def blockWidth (E L d : PTm k) : PTm k := (E*L)*(d*d)

ipra_subst blockWidth [PTm.subst_mul]

private def transitionOffset (E L d X x H : PTm k) : PTm k :=
  blockWidth E L d * X + blockWidth E L d + (E*(H*H))*x

ipra_subst transitionOffset [subst_blockWidth, PTm.subst_add, PTm.subst_mul]

/-- Compute the original edge entry from the raw source coefficient
word without separate transition or letter address schedules. -/
def edgeEntryFromMixedRadixRawWord
    (P C Q E O X x y H i j prime cut initial W rowExp colExp : PTm k) : PTm k :=
  let L := letterCount Q
  let d := variableCount Q
  edgeEntryFromRawWord P C Q E O y prime cut initial W
    (edgeTransitionAddresses E H (transitionOffset E L d X x H) i j)
    (edgeLetterAddresses E L d (blockWidth E L d*x))
    (edgeLetterAddresses E L d (blockWidth E L d*X)) rowExp colExp

ipra_subst edgeEntryFromMixedRadixRawWord [subst_edgeEntryFromRawWord, subst_edgeTransitionAddresses,
  subst_edgeLetterAddresses, subst_transitionOffset, subst_blockWidth, PTm.subst_mul, subst_fstT, subst_sndT]

/-- The exact origin, terminus, and transition addresses of a raw
source contraction, all in the same residue word and basis. -/
theorem edge_entry_from_mixed_radix_raw_word_reads_sum
    {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C Q E O X x y H i j prime cut initial W : PTm k)
    (hq : 0 < termValue (modulus P) e) (hd : 1 < termValue (variableCount Q) e)
    (hInitial : termValue initial e ≤ 1) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ a b, basis a * basis b = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num a.val) (num b.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1)
    (rowExp colExp : Fin (termValue (exponentCount Q) e)) :
    let q := termValue (modulus P) e
    let D := termValue (width P) e
    let B := termValue E e
    let N := termValue (letterCount Q) e
    let d := termValue (variableCount Q) e
    let h := termValue H e
    let blocks := B*N*(d*d)
    let read := fun a : ℕ => ∑ l : Fin D,
      φ (((termValue W e / q^(l.val + D*a)) % q : ℕ) : ZMod q) * basis l
    let origin := fun (b : Fin B) (s : Fin N) (r c : Fin d) =>
      read (c.val + d*(r.val + d*(s.val + N*(b.val+B*termValue x e))))
    let terminus := fun (b : Fin B) (s : Fin N) (r c : Fin d) =>
      read (blocks * termValue X e + c.val + d*(r.val+d*(s.val+N*b.val)))
    let transition := fun (b : Fin B) =>
      read (blocks * termValue X e + blocks + termValue j e +
        h*(termValue i e + h*(b.val+B*termValue x e)))
    readResidueVector φ (edgeEntryFromMixedRadixRawWord P C Q E O X x y H i j prime cut initial W
      (num rowExp.val) (num colExp.val)) (width P) basis =
      ∑ b : Fin B,
        if termValue (entry O (num b.val)) e = termValue y e then
          transition b *
            ∑ t : Fin (termValue (exponentCount Q) e),
              φ (termValue prime e)^arrayDepth (termValue cut e) (termValue initial e) (exponentEquiv Q e t) *
                (letterValue (origin b) (exponentEquiv Q e colExp) (exponentEquiv Q e t) *
                  letterValue (terminus b) (exponentEquiv Q e t) (exponentEquiv Q e rowExp))
        else 0 := by
  dsimp only
  unfold edgeEntryFromMixedRadixRawWord
  rw [edge_entry_from_raw_word_reads_sum φ _ _ _ _ _ _ _ _ _ _ _ _ hq hd hInitial basis
    hTable hUnit rowExp colExp]
  have originAddress (b : Fin (termValue E e)) (s : Fin (termValue (letterCount Q) e))
      (r c : Fin (termValue (variableCount Q) e)) :
      termValue (cell (entry (entry (edgeLetterAddresses E (letterCount Q) (variableCount Q)
        (blockWidth E (letterCount Q) (variableCount Q)*x)) (num b.val)) (num s.val))
        (num r.val) (num c.val)) e =
        c.val + termValue (variableCount Q) e*(r.val + termValue (variableCount Q) e*
          (s.val + termValue (letterCount Q) e*(b.val+termValue E e*termValue x e))) := by
    rw [read_edge_letter_address]
    simp only [blockWidth, eval_mul]
    ring
  have terminusAddress (b : Fin (termValue E e)) (s : Fin (termValue (letterCount Q) e))
      (r c : Fin (termValue (variableCount Q) e)) :
      termValue (cell (entry (entry (edgeLetterAddresses E (letterCount Q) (variableCount Q)
        (blockWidth E (letterCount Q) (variableCount Q)*X)) (num b.val)) (num s.val))
        (num r.val) (num c.val)) e =
        termValue E e*termValue (letterCount Q) e*(termValue (variableCount Q) e*
          termValue (variableCount Q) e)*termValue X e +
          c.val + termValue (variableCount Q) e*(r.val+termValue (variableCount Q) e*
            (s.val+termValue (letterCount Q) e*b.val)) := by
    rw [read_edge_letter_address]
    simp only [blockWidth, eval_mul]
  have transitionAddress (b : Fin (termValue E e)) :
      termValue (entry (edgeTransitionAddresses E H (transitionOffset E (letterCount Q)
        (variableCount Q) X x H) i j) (num b.val)) e =
        termValue E e*termValue (letterCount Q) e*(termValue (variableCount Q) e*
          termValue (variableCount Q) e)*termValue X e +
        termValue E e*termValue (letterCount Q) e*(termValue (variableCount Q) e*
          termValue (variableCount Q) e) + termValue j e +
        termValue H e*(termValue i e + termValue H e*(b.val+termValue E e*termValue x e)) := by
    rw [read_edge_transition_address]
    simp only [transitionOffset, blockWidth, eval_add, eval_mul]
    ring
  simp_rw [readRawRow, originAddress, terminusAddress, transitionAddress]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMixedRadixRawEdge
