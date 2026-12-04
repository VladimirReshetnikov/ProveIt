import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthQuotientSearch

/-!
# Divisibility readback for the bounded Hecke minor search

The result refers to the determinant of the same packed augmented
matrix. The residue basis is what makes the finite quotient search
complete for an actual divisibility witness.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSearchDivisibility

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthPackedMinor (modulus width order unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthResidueDeterminant (residue_determinant_reads_det)
open HeckeColengthSelectedDeterminant
  (residueWordVector selectedDeterminant packedSelectedMatrix residue_matrix_eq_packed_selected_matrix)
open HeckeColengthQuotientWitness (quotient_witness_sound quotient_witness_complete)
open HeckeColengthQuotientSearch (selectedQuotientSearch searchLimit read_selected_quotient_search exists_quotient_word)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 230000

variable {k : ℕ}

/-- The actual search succeeds precisely when some bounded selection
has a determinant dividing the target scalar in the finite residue
algebra. The hypotheses realize the literal unit and multiplication
words in a full residue basis. -/
theorem selected_quotient_search_iff_dvd {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C v a : PTm k)
    (hq : 1 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (isBasis : Function.Bijective
      (fun u : Fin (termValue (width P) e) → ZMod (termValue (modulus P) e) =>
        ∑ l, φ (u l) * basis l))
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1) :
    termValue (selectedQuotientSearch P C v a) e < termValue (searchLimit P) e ↔
      ∃ W < (termValue (order P) e + termValue (order P) e)^termValue (order P) e,
        (packedSelectedMatrix φ v (num W) basis).det ∣ φ (termValue a e) := by
  have positive : 0 < termValue (modulus P) e := Nat.zero_lt_of_lt hq
  have readDet (W : ℕ) :
      readResidueVector φ (selectedDeterminant P v (num W) C) (width P) basis =
        (packedSelectedMatrix φ v (num W) basis).det := by
    unfold selectedDeterminant
    rw [residue_determinant_reads_det φ _ _ _ _ _ positive basis hTable hUnit,
      residue_matrix_eq_packed_selected_matrix φ v (num W) positive basis]
  rw [read_selected_quotient_search]
  constructor
  · rintro ⟨W, hW, U, _, pass⟩
    have h := quotient_witness_sound φ C (selectedDeterminant P v (num W) C) a (num U)
      positive basis hTable hUnit pass
    rw [readDet W] at h
    exact ⟨W, hW, _, h.symm⟩
  · rintro ⟨W, hW, z, hz⟩
    obtain ⟨coordinates, hCoordinates⟩ := isBasis.surjective z
    obtain ⟨U, hU, hRead⟩ := exists_quotient_word P e hq coordinates
    refine ⟨W, hW, U, ?_, ?_⟩
    · simpa only [HeckeColengthQuotientSearch.read_quotient_bound] using hU
    · apply quotient_witness_complete φ C (selectedDeterminant P v (num W) C) a (num U)
        positive basis isBasis.injective hTable hUnit
      rw [readDet W]
      unfold readResidueVector
      simp_rw [hRead]
      change (∑ l, φ (coordinates l) * basis l) = z at hCoordinates
      rw [hCoordinates]
      exact hz.symm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSearchDivisibility
