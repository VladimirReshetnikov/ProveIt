import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixCongruence
import IPRADerivations.Foundations.BoundedSyntax

/-! Bounded syntax and coordinate introduction for residue matrix equality. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixRelation

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices equalResidueMatricesDims)

set_option autoImplicit false
set_option maxHeartbeats 530000

variable {k : ℕ} {Γ : List (Fm PTm k)}

abbrev shiftThree (x : PTm k) : PTm (k+3) := Syn.shift (Syn.shift (Syn.shift x))

/-- The three live coordinates of a residue matrix entry, with the row,
column and residue digit at variables two, one and zero. -/
def matrixEntryDimsContext (d rows cols : PTm k) (Γ : List (Fm PTm k)) : List (Fm PTm (k+3)) :=
  lt (var 0) (shiftThree d) :: (lt (var 0) (Syn.shift (Syn.shift cols)) ::
    (lt (var 0) (Syn.shift rows) :: Γ.map Fm.shift).map Fm.shift).map Fm.shift

private theorem fin_succ_one : Fin.succ (1 : Fin (k+2)) = (2 : Fin (k+3)) := by
  apply Fin.ext
  simp

theorem matrix_entry_dims_row_bound (d rows cols : PTm k) :
    matrixEntryDimsContext d rows cols Γ ⊢[PRAAx] lt (var 2) (shiftThree rows) := by
  have first : lt (var 0) (Syn.shift rows) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift rows) := Prf.hyp0
  simpa only [matrixEntryDimsContext, shiftThree, Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one, fin_succ_one] using
    (first.shift.wk.shift.wk : matrixEntryDimsContext d rows cols Γ ⊢[PRAAx] (lt (var 0) (Syn.shift rows)).shift.shift)

theorem matrix_entry_dims_column_bound (d rows cols : PTm k) :
    matrixEntryDimsContext d rows cols Γ ⊢[PRAAx] lt (var 1) (shiftThree cols) := by
  have second : lt (var 0) (Syn.shift (Syn.shift cols)) ::
      (lt (var 0) (Syn.shift rows) :: Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift cols)) := Prf.hyp0
  simpa only [matrixEntryDimsContext, shiftThree, Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using
    (second.shift.wk : matrixEntryDimsContext d rows cols Γ ⊢[PRAAx] (lt (var 0) (Syn.shift (Syn.shift cols))).shift)

theorem matrix_entry_dims_digit_bound (d rows cols : PTm k) :
    matrixEntryDimsContext d rows cols Γ ⊢[PRAAx] lt (var 0) (shiftThree d) := Prf.hyp0

theorem matrix_entry_dims_hyp {φ : Fm PTm k} (d rows cols : PTm k) (h : Γ ⊢[PRAAx] φ) :
    matrixEntryDimsContext d rows cols Γ ⊢[PRAAx] φ.shift.shift.shift := h.shift.wk.shift.wk.shift.wk

/-- Construct the full bounded comparison from the proof at the three
open live entry addresses. -/
theorem equal_residue_matrices_dims_intro (q d rows cols A B : PTm k)
    (coords : matrixEntryDimsContext d rows cols Γ ⊢[PRAAx]
      rem (entry (cell (shiftThree A) (var 2) (var 1)) (var 0)) (shiftThree q) ≐
        rem (entry (cell (shiftThree B) (var 2) (var 1)) (var 0)) (shiftThree q)) :
    Γ ⊢[PRAAx] equalResidueMatricesDims q d rows cols A B := by
  refine .allI (.impI (.allI (.impI (.allI (.impI ?_)))))
  simpa only [matrixEntryDimsContext, shiftThree, Syn.shift, subst_cell, Syn.subst_var, Fin.succ_zero_eq_one,
    fin_succ_one] using coords

theorem equal_residue_matrices_dims_refl (q d rows cols A : PTm k) : Γ ⊢[PRAAx] equalResidueMatricesDims q d rows cols A A :=
  equal_residue_matrices_dims_intro q d rows cols A A (.eqRefl _)

/-- The three live coordinates in the square case. -/
def matrixEntryContext (d n : PTm k) (Γ : List (Fm PTm k)) : List (Fm PTm (k+3)) :=
  matrixEntryDimsContext d n n Γ

theorem matrix_entry_row_bound (d n : PTm k) :
    matrixEntryContext d n Γ ⊢[PRAAx] lt (var 2) (shiftThree n) :=
  matrix_entry_dims_row_bound d n n

theorem matrix_entry_column_bound (d n : PTm k) :
    matrixEntryContext d n Γ ⊢[PRAAx] lt (var 1) (shiftThree n) :=
  matrix_entry_dims_column_bound d n n

theorem matrix_entry_digit_bound (d n : PTm k) :
    matrixEntryContext d n Γ ⊢[PRAAx] lt (var 0) (shiftThree d) :=
  matrix_entry_dims_digit_bound d n n

theorem matrix_entry_hyp {φ : Fm PTm k} (d n : PTm k) (h : Γ ⊢[PRAAx] φ) :
    matrixEntryContext d n Γ ⊢[PRAAx] φ.shift.shift.shift :=
  matrix_entry_dims_hyp d n n h

theorem equal_residue_matrices_intro (q d n A B : PTm k)
    (coords : matrixEntryContext d n Γ ⊢[PRAAx]
      rem (entry (cell (shiftThree A) (var 2) (var 1)) (var 0)) (shiftThree q) ≐
        rem (entry (cell (shiftThree B) (var 2) (var 1)) (var 0)) (shiftThree q)) :
    Γ ⊢[PRAAx] equalResidueMatrices q d n A B :=
  equal_residue_matrices_dims_intro q d n n A B coords

theorem equal_residue_matrices_refl (q d n A : PTm k) : Γ ⊢[PRAAx] equalResidueMatrices q d n A A :=
  equal_residue_matrices_dims_refl q d n n A

private def vectorSyntax (q d X Y : PTm k) : BFm k :=
  .all d (.eq (rem (entry (Syn.shift X) (var 0)) (Syn.shift q))
    (rem (entry (Syn.shift Y) (var 0)) (Syn.shift q)))

private def rowSyntax (q d n A B i : PTm k) : BFm k :=
  .all n (vectorSyntax (Syn.shift q) (Syn.shift d)
    (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (Syn.shift i) (var 0)))

/-- The exact bounded syntax of the residue-coordinate matrix comparison. -/
def residueMatrixEqualitySyntax (q d n A B : PTm k) : BFm k :=
  .all n (rowSyntax (Syn.shift q) (Syn.shift d) (Syn.shift n) (Syn.shift A) (Syn.shift B) (var 0))

theorem residue_matrix_equality_syntax (q d n A B : PTm k) :
    formula (residueMatrixEqualitySyntax q d n A B) = equalResidueMatrices q d n A B := rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixRelation
