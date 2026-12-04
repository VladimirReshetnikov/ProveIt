import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueUnitReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthMixedRadixRawMatrix

/-!
# The original raw determinant with a computed residue unit

Use the unit recovered from the actual multiplication word in both
the raw matrix computation and the selected determinant fold.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width residuePacket subst_residuePacket)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthSelectedDeterminant (residueWordVector read_residue_word_vector_at
  selectedDeterminant subst_selectedDeterminant)
open HeckeColengthMixedRadixRawMatrix (mixedRadixRawPacket subst_mixedRadixRawPacket)
open HeckeColengthResidueUnitSearch (residueUnitWord subst_residueUnitWord)
open HeckeColengthResidueUnitReading (residue_unit_word_reads_one)
open HeckeColengthExponentReading (word_eq_of_digits)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ}

/-- A word describing the coefficient modulus and width before the
unit, raw matrix, and selected determinant have been computed. -/
abbrev residueDimensions (q D : PTm k) : PTm k := residuePacket q D zero zero zero

/-- The original raw-matrix packet using the computed unit in its
coefficient seed. The supplied data have no unit-word field. -/
def rawPacketFromTensor (q D C S : PTm k) : PTm k :=
  let U := residueUnitWord (residueDimensions q D) C
  mixedRadixRawPacket (residuePacket q D zero zero U) C S

ipra_subst rawPacketFromTensor [residueDimensions, subst_residuePacket, subst_residueUnitWord,
  subst_mixedRadixRawPacket]

/-- Evaluate the same selected minor starting its folds with the
unit of the packed multiplication tensor. -/
def selectedRawDeterminantFromTensor (q D C S v W : PTm k) : PTm k :=
  selectedDeterminant (rawPacketFromTensor q D C S) v W C

ipra_subst selectedRawDeterminantFromTensor [subst_selectedDeterminant, subst_rawPacketFromTensor]

theorem read_residue_unit_word_eq {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C U : PTm k)
    (hq : 1 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (independent : Function.Injective
      (fun u : Fin (termValue (width P) e) → ZMod (termValue (modulus P) e) =>
        ∑ l, φ (u l) * basis l))
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (bounded : termValue U e < (termValue (modulus P) e)^termValue (width P) e)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) U) (width P) basis = 1) :
    termValue (residueUnitWord P C) e = termValue U e := by
  obtain ⟨bound, hFound⟩ := residue_unit_word_reads_one φ C hq basis independent hTable ⟨_, hUnit⟩
  have same := independent (hFound.trans hUnit.symm)
  apply word_eq_of_digits (by omega) bound bounded
  intro l
  have h := congrArg ZMod.val (congrFun same l)
  change ((termValue (entry (residueWordVector (modulus P) (width P)
    (residueUnitWord P C)) (num l.val)) e : ZMod (termValue (modulus P) e))).val =
    ((termValue (entry (residueWordVector (modulus P) (width P) U) (num l.val)) e :
      ZMod (termValue (modulus P) e))).val at h
  rw [read_residue_word_vector_at _ _ _ e (by omega), read_residue_word_vector_at _ _ _ e (by omega),
    ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega))] at h
  exact h

/-- The computed unit has precisely the old bounded native residue
value. Substituting it before the raw matrix and determinant folds
therefore preserves the whole selected determinant vector. -/
theorem read_selected_raw_determinant_from_tensor_eq {K : Type*} [CommRing K]
    (q D C S v W U : PTm k) (e : Fin k → ℕ)
    (φ : ZMod (termValue (modulus (residueDimensions q D)) e) →+* K)
    (hq : 1 < termValue (modulus (residueDimensions q D)) e)
    (basis : Fin (termValue (width (residueDimensions q D)) e) → K)
    (independent : Function.Injective
      (fun u : Fin (termValue (width (residueDimensions q D)) e) →
        ZMod (termValue (modulus (residueDimensions q D)) e) => ∑ l, φ (u l) * basis l))
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width (residueDimensions q D)) e),
      φ (termValue (basisProductEntry (productTable (residueDimensions q D) C)
        (num i.val) (num j.val) (num l.val)) e) * basis l)
    (bounded : termValue U e < (termValue (modulus (residueDimensions q D)) e)^
      termValue (width (residueDimensions q D)) e)
    (hUnit : readResidueVector φ (residueWordVector (modulus (residueDimensions q D))
      (width (residueDimensions q D)) U) (width (residueDimensions q D)) basis = 1) :
    termValue (selectedRawDeterminantFromTensor q D C S v W) e =
      termValue (selectedDeterminant (mixedRadixRawPacket (residuePacket q D zero zero U) C S) v W C) e := by
  have same := read_residue_unit_word_eq φ C U hq basis independent hTable bounded hUnit
  let body : PTm (k+1) := selectedDeterminant (mixedRadixRawPacket
    (residuePacket (Syn.shift q) (Syn.shift D) zero zero (var 0)) (Syn.shift C) (Syn.shift S))
    (Syn.shift v) (Syn.shift W) (Syn.shift C)
  have read (X : PTm k) :
      termValue (selectedDeterminant (mixedRadixRawPacket (residuePacket q D zero zero X) C S) v W C) e =
        termValue body (fun i => termValue (Syn.inst X i) e) := by
    rw [← term_subst]
    simp only [body, subst_selectedDeterminant, subst_mixedRadixRawPacket, subst_residuePacket,
      Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero, LeanProofs.ConciseIPRA.PTm.subst_zero]
  unfold selectedRawDeterminantFromTensor rawPacketFromTensor
  rw [read, read]
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i
  · simpa only [Syn.inst_zero] using same
  · rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitDeterminant
