import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithColumnAction
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixRelation

/-! The equality between the active matrix and its reconstructed projection
of the original source is a bounded test on the original column tape. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceAlignment

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueMatrixRelation (matrixEntryContext shiftThree)
open HeckeColengthSmithColumnAction (smithColumnAgreement subst_smithColumnAgreement)
open TerminalJetResidueProducts (equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 690000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Each active column agrees with the reconstructed column at its original address. -/
def activeColumnsAgree (Q d A B columns n : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶
    smithColumnAgreement (Syn.shift Q) (Syn.shift d) (Syn.shift A) (Syn.shift B) (Syn.shift n)
      (var 0) (entry (Syn.shift columns) (var 0)))
ipra_subst activeColumnsAgree [subst_lt, subst_smithColumnAgreement, subst_entry, Syn.subst_shift, Syn.shift_subst]

theorem active_columns_agree_at (Q d A B columns n j : PTm k)
    (agree : Γ ⊢[PRAAx] activeColumnsAgree Q d A B columns n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] smithColumnAgreement Q d A B n j (entry columns j) := by
  have rule : Γ ⊢[PRAAx] lt j n ⟶ smithColumnAgreement Q d A B n j (entry columns j) := by
    ipra_simpa_inst [activeColumnsAgree, Fm.subst_imp, subst_lt, subst_smithColumnAgreement, subst_entry] using agree.allE j
  exact rule.impE hj

private theorem fin_succ_one : Fin.succ (1 : Fin (k+2)) = (2 : Fin (k+3)) := by
  apply Fin.ext
  simp

/-- The same three-address context as ordinary matrix equality, here
with the active column at variable two and the active row at variable one. -/
theorem active_columns_agree_intro (Q d A B columns n : PTm k)
    (coords : matrixEntryContext d n Γ ⊢[PRAAx]
      rem (entry (cell (shiftThree A) (var 1) (var 2)) (var 0)) (shiftThree Q) ≐
        rem (entry (cell (shiftThree B) (var 1) (entry (shiftThree columns) (var 2))) (var 0)) (shiftThree Q)) :
    Γ ⊢[PRAAx] activeColumnsAgree Q d A B columns n := by
  refine .allI (.impI (.allI (.impI (.allI (.impI ?_)))))
  simpa only [matrixEntryContext, shiftThree, Syn.shift, subst_cell, subst_entry, Syn.subst_var,
    Fin.succ_zero_eq_one, fin_succ_one] using coords

private def digitsSyntax (Q d W X : PTm k) : BFm k :=
  .all d (.eq (rem (entry (Syn.shift W) (var 0)) (Syn.shift Q))
    (rem (entry (Syn.shift X) (var 0)) (Syn.shift Q)))

private def rowsSyntax (Q d A B n j t : PTm k) : BFm k :=
  .all n (digitsSyntax (Syn.shift Q) (Syn.shift d)
    (cell (Syn.shift A) (var 0) (Syn.shift j)) (cell (Syn.shift B) (var 0) (Syn.shift t)))

private def alignmentSyntax (Q d A B columns n : PTm k) : BFm k :=
  .all n (rowsSyntax (Syn.shift Q) (Syn.shift d) (Syn.shift A) (Syn.shift B) (Syn.shift n)
    (var 0) (entry (Syn.shift columns) (var 0)))

private theorem alignment_syntax (Q d A B columns n : PTm k) :
    formula (alignmentSyntax Q d A B columns n) = activeColumnsAgree Q d A B columns n := rfl

/-- A quantifier-free certificate for alignment on all live coordinates. -/
def activeColumnsAgreeBit (Q d A B columns n : PTm k) : PTm k :=
  bit (alignmentSyntax (var 0) (var 1) (var 2) (var 3) (var 4) (var (Fin.succ 4))) ![Q,d,A,B,columns,n]
ipra_subst activeColumnsAgreeBit [bit_subst]

theorem active_columns_agree_reflect (Q d A B columns n : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (activeColumnsAgreeBit Q d A B columns n ≐ one) (activeColumnsAgree Q d A B columns n) := by
  simpa only [activeColumnsAgreeBit, alignment_syntax, subst_activeColumnsAgree, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons] using
    bounded_reflection (Γ := Γ) (alignmentSyntax (var 0) (var 1) (var 2) (var 3) (var 4) (var (Fin.succ 4))) ![Q,d,A,B,columns,n]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceAlignment
