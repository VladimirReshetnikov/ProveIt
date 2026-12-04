import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthQuotientSearch
import IPRADerivations.Foundations.BooleanizationCorollaries

/-!
# Evaluate a localized source entry in the marked residue basis

The numerator and denominator are supplied as residue words. The
same tensor as the source contraction multiplies the denominator
by each bounded quotient candidate.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLocalizedQuotient

open_ipra exports
open LeanProofs.IPRA.Foundations.BooleanizationCorollaries
  (first first_found inst2_nf nf)
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_cases)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthQuotientWitness (vectorAgreementBit subst_vectorAgreementBit vector_agreement_at quotientProduct)
open HeckeColengthQuotientSearch (quotientBound subst_quotientBound)

set_option autoImplicit false
set_option maxHeartbeats 440000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Read a bounded coefficient word in the literal residue basis. -/
abbrev wordVector (P A : PTm k) : PTm k :=
  residueWordVector (modulus P) (width P) A

/-- Multiply a candidate by the supplied denominator, using the
actual multiplication tensor of the selected local basis. -/
abbrev localizedProduct (P C D W : PTm k) : PTm k :=
  quotientProduct P C (wordVector P D) W

/-- The exact test of denominator times candidate equals numerator. -/
def localizedEquationBit (P C D A W : PTm k) : PTm k :=
  vectorAgreementBit (localizedProduct P C D W) (wordVector P A) (width P)

ipra_subst localizedEquationBit [localizedProduct, quotientProduct, wordVector, residueWordVector,
  TerminalRowMultiplicity.subst_digitRows, subst_productVector, subst_productTable,
  subst_vectorAgreementBit, subst_fstT, subst_sndT]

private def query (P C D A : PTm k) : PTm k := pairT (pairT P C) (pairT D A)

ipra_subst query [subst_pairT]

private def candidate : PTm 2 :=
  localizedEquationBit (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem candidate_at (P C D A W : PTm k) :
    Γ ⊢[PRAAx] inst2 candidate W (query P C D A) ≐ localizedEquationBit P C D A W := by
  simp only [candidate, query, inst2, subst_localizedEquationBit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT D A)
  have da := snd_pair (Γ := Γ) (pairT P C) (pairT D A)
  ipra_congr (localizedEquationBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst pc).eqTrans (fst_pair P C), (congrSnd pc).eqTrans (snd_pair P C),
      (congrFst da).eqTrans (fst_pair D A), (congrSnd da).eqTrans (snd_pair D A), .eqRefl W]

/-- Compute the quotient word, using the exclusive bound as the
failure value. -/
def localizedQuotientWord (P C D A : PTm k) : PTm k :=
  first candidate (quotientBound P) (query P C D A)

ipra_subst localizedQuotientWord [first, Search.mu, subst_ap2, subst_quotientBound, subst_query]

theorem localized_quotient_word_passes (P C D A : PTm k)
    (h : Γ ⊢[PRAAx] lt (localizedQuotientWord P C D A) (quotientBound P)) :
    Γ ⊢[PRAAx] localizedEquationBit P C D A (localizedQuotientWord P C D A) ≐ one := by
  let W := localizedQuotientWord P C D A
  have test := candidate_at (Γ := Γ) P C D A W
  have cases : Γ ⊢[PRAAx] (localizedEquationBit P C D A W ≐ zero) ⋎
      (localizedEquationBit P C D A W ≐ one) := by
    unfold localizedEquationBit vectorAgreementBit
    exact bit_cases _ _
  have read : Γ ⊢[PRAAx] (inst2 candidate W (query P C D A) ≐ zero) ⋎
      (inst2 candidate W (query P C D A) ≐ one) :=
    .orE cases (.orI₁ (test.wk.eqTrans Prf.hyp0)) (.orI₂ (test.wk.eqTrans Prf.hyp0))
  exact test.eqSymm.eqTrans (first_found candidate read h)

theorem localized_quotient_word_of_witness (P C D A W : PTm k)
    (hW : Γ ⊢[PRAAx] lt W (quotientBound P))
    (pass : Γ ⊢[PRAAx] localizedEquationBit P C D A W ≐ one) :
    Γ ⊢[PRAAx] lt (localizedQuotientWord P C D A) (quotientBound P) := by
  have accepted := (candidate_at P C D A W).eqTrans pass
  have vanishes : Γ ⊢[PRAAx] inst2 (nf candidate) W (query P C D A) ≐ zero := by
    rw [inst2_nf]
    exact (congrMonus (.eqRefl one) accepted).eqTrans (monus_self one)
  exact (Search.search_found vanishes hW).andE₁

/-- The actual returned word solves the coordinate equations
inside iPRA, with the coordinate still open. -/
theorem localized_quotient_word_at (P C D A j : PTm k)
    (h : Γ ⊢[PRAAx] lt (localizedQuotientWord P C D A) (quotientBound P))
    (hj : Γ ⊢[PRAAx] lt j (width P)) :
    Γ ⊢[PRAAx] entry (localizedProduct P C D (localizedQuotientWord P C D A)) j ≐
      entry (wordVector P A) j :=
  vector_agreement_at _ _ _ _ (localized_quotient_word_passes P C D A h) hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLocalizedQuotient
