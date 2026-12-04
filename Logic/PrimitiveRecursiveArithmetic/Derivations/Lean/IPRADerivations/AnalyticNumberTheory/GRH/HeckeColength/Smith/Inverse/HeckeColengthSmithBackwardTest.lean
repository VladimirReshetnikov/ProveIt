import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithBackwardBasis
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithColumnAction
import IPRADerivations.Foundations.BoundedSyntax

/-! Bounded arithmetic recognizes the computed backward projection
onto the selected original coefficient column. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackwardTest

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthSmithBackwardBasis (smithBasisBackward subst_smithBasisBackward)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix subst_smithBasisPrefix smithEmittedBasis subst_smithEmittedBasis)
open HeckeColengthSmithColumnAction (smithColumnAgreement subst_smithColumnAgreement)

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def columnAgreementSyntax (Q d A B w j t : PTm k) : BFm k :=
  let a := cell (Syn.shift A) (var 0) (Syn.shift j)
  let b := cell (Syn.shift B) (var 0) (Syn.shift t)
  .all w (.all (Syn.shift d) (.eq
    (rem (entry (Syn.shift a) (var 0)) (Syn.shift (Syn.shift Q)))
    (rem (entry (Syn.shift b) (var 0)) (Syn.shift (Syn.shift Q)))))

private theorem column_agreement_syntax (Q d A B w j t : PTm k) :
    formula (columnAgreementSyntax Q d A B w j t) = smithColumnAgreement Q d A B w j t := rfl

/-- Test equality on the two given columns for every pertinent row digit. -/
def smithColumnAgreementBit (Q d A B w j t : PTm k) : PTm k :=
  bit (columnAgreementSyntax (var 0) (var 1) (var 2) (var 3) (var 4) (var (Fin.succ 4))
    (var (Fin.succ (Fin.succ 4)))) ![Q,d,A,B,w,j,t]
ipra_subst smithColumnAgreementBit [bit_subst]

theorem smith_column_agreement_reflect (Q d A B w j t : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (smithColumnAgreementBit Q d A B w j t ≐ one) (smithColumnAgreement Q d A B w j t) := by
  simpa only [smithColumnAgreementBit, column_agreement_syntax, subst_smithColumnAgreement, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons] using
    bounded_reflection (Γ := Γ)
      (columnAgreementSyntax (var 0) (var 1) (var 2) (var 3) (var 4) (var (Fin.succ 4))
        (var (Fin.succ (Fin.succ 4)))) ![Q,d,A,B,w,j,t]

/-- The computed backward product and the matching forward basis agree
at an original ambient column, over the recovered row count. -/
def smithBackwardProjectionBit (P C p H A n U s j : PTm k) : PTm k :=
  let K := smithBasisBackward P C p H A n U s
  let E := smithEmittedBasis P C p H A n U
  let B := smithBasisPrefix P C p H A n U (monus n s)
  let X := residueMatrixProductRect P C K E n n
  smithColumnAgreementBit (modulus P) (width P) X B s j j

ipra_subst smithBackwardProjectionBit [subst_smithBasisBackward, subst_smithEmittedBasis, subst_smithBasisPrefix,
  subst_smithColumnAgreementBit, subst_residueMatrixProductRect, PTm.subst_monus, modulus, width, subst_fstT, subst_sndT]

theorem smith_backward_projection_reflect (P C p H A n U s j : PTm k) :
    let K := smithBasisBackward P C p H A n U s
    let E := smithEmittedBasis P C p H A n U
    let B := smithBasisPrefix P C p H A n U (monus n s)
    let X := residueMatrixProductRect P C K E n n
    Γ ⊢[PRAAx] Fm.iff (smithBackwardProjectionBit P C p H A n U s j ≐ one)
      (smithColumnAgreement (modulus P) (width P) X B s j j) :=
  smith_column_agreement_reflect _ _ _ _ _ _ _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackwardTest
