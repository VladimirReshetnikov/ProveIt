import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAssignmentHistogram
import IPRADerivations.Foundations.BooleanizationCorollaries

/-!
# Compute the ordered column factors from the input exponents

Find the first base-rank word having the prescribed column histogram.
The successful word gives the actual columns used in the literal
symmetric-power factor product.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnWord

open_ipra exports
open LeanProofs.IPRA.Foundations.BooleanizationCorollaries (first first_le first_found inst2_nf nf)
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_cases)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthAssignmentHistogram (assignmentCount assignmentBit subst_assignmentBit assignment_count_at)

set_option autoImplicit false
set_option maxHeartbeats 260000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def columnData (d N A : PTm k) : PTm k := pairT (pairT d N) A

ipra_subst columnData [subst_pairT]

private def candidateBody : PTm 2 :=
  assignmentBit (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) (sndT (var 1))

private theorem candidate_body_at (d N A W : PTm k) :
    Γ ⊢[PRAAx] inst2 candidateBody W (columnData d N A) ≐ assignmentBit d N W A := by
  simp only [candidateBody, columnData, inst2, subst_assignmentBit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have dn := fst_pair (Γ := Γ) (pairT d N) A
  ipra_congr (assignmentBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [(congrFst dn).eqTrans (fst_pair d N), (congrSnd dn).eqTrans (snd_pair d N),
      .eqRefl W, snd_pair (pairT d N) A]

/-- The actual bounded search returns a column word of the required
multiplicities or the bound itself as the failure value. -/
def columnWord (d N A : PTm k) : PTm k :=
  first candidateBody (pw d N) (columnData d N A)

ipra_subst columnWord [first, Search.mu, subst_ap2, subst_columnData]

theorem column_word_le (d N A : PTm k) : Γ ⊢[PRAAx] le (columnWord d N A) (pw d N) :=
  first_le candidateBody _ _

/-- A successful result has the prescribed exact multiplicities. -/
theorem column_word_accepted (d N A : PTm k) (h : Γ ⊢[PRAAx] lt (columnWord d N A) (pw d N)) :
    Γ ⊢[PRAAx] assignmentBit d N (columnWord d N A) A ≐ one := by
  let W := columnWord d N A
  have eq := candidate_body_at (Γ := Γ) d N A W
  have cases : Γ ⊢[PRAAx] (assignmentBit d N W A ≐ zero) ⋎ (assignmentBit d N W A ≐ one) := by
    unfold assignmentBit
    exact bit_cases _ _
  have casesBody : Γ ⊢[PRAAx]
      (inst2 candidateBody W (columnData d N A) ≐ zero) ⋎
        (inst2 candidateBody W (columnData d N A) ≐ one) :=
    .orE cases (.orI₁ (eq.wk.eqTrans Prf.hyp0)) (.orI₂ (eq.wk.eqTrans Prf.hyp0))
  exact eq.eqSymm.eqTrans (first_found candidateBody casesBody h)

theorem column_word_count_at (d N A r : PTm k) (hr : Γ ⊢[PRAAx] lt r d)
    (h : Γ ⊢[PRAAx] lt (columnWord d N A) (pw d N)) :
    Γ ⊢[PRAAx] assignmentCount d N (columnWord d N A) r ≐ entry A r :=
  assignment_count_at d N (columnWord d N A) A r hr (column_word_accepted d N A h)

/-- Any adequate bounded column list ensures that the actual
search returns a list with the prescribed multiplicities. -/
theorem column_word_of_witness (d N A W : PTm k) (hw : Γ ⊢[PRAAx] lt W (pw d N))
    (h : Γ ⊢[PRAAx] assignmentBit d N W A ≐ one) :
    Γ ⊢[PRAAx] lt (columnWord d N A) (pw d N) := by
  have chosen := (candidate_body_at d N A W).eqTrans h
  have zeroProof : Γ ⊢[PRAAx] inst2 (nf candidateBody) W (columnData d N A) ≐ zero := by
    rw [inst2_nf]
    exact (congrMonus (.eqRefl one) chosen).eqTrans (monus_self one)
  exact (Search.search_found zeroProof hw).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnWord
