import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithRunningKilled
import IPRADerivations.Foundations.BoundedSyntax

/-! Zero in one original column is a bounded test over the live rows
and residue coordinates of the computed source projection. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithKilledColumnTest

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthPackedMinor (width)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix subst_smithBasisPrefix)
open HeckeColengthSmithColumnHistory (smithColumnLive subst_smithColumnLive)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField)
open HeckeColengthSmithKilledColumns (smithZeroColumn subst_smithZeroColumn)

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {k : ℕ} {Γ : List (Fm PTm k)}

abbrev shiftTwo (x : PTm k) : PTm (k+2) := Syn.shift (Syn.shift x)

/-- The row and residue digit addressed by the two bounded quantifiers. -/
def zeroColumnContext (d w : PTm k) (Γ : List (Fm PTm k)) : List (Fm PTm (k+2)) :=
  lt (var 0) (shiftTwo d) :: (lt (var 0) (Syn.shift w) :: Γ.map Fm.shift).map Fm.shift

theorem zero_column_row_bound (d w : PTm k) :
    zeroColumnContext d w Γ ⊢[PRAAx] lt (var 1) (shiftTwo w) := by
  have row : lt (var 0) (Syn.shift w) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift w) := Prf.hyp0
  simpa only [zeroColumnContext, shiftTwo, Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using
    (row.shift.wk : zeroColumnContext d w Γ ⊢[PRAAx] (lt (var 0) (Syn.shift w)).shift)

theorem zero_column_digit_bound (d w : PTm k) :
    zeroColumnContext d w Γ ⊢[PRAAx] lt (var 0) (shiftTwo d) := Prf.hyp0

theorem zero_column_hyp {φ : Fm PTm k} (d w : PTm k) (h : Γ ⊢[PRAAx] φ) :
    zeroColumnContext d w Γ ⊢[PRAAx] φ.shift.shift := h.shift.wk.shift.wk

theorem smith_zero_column_intro (d B w j : PTm k)
    (coords : zeroColumnContext d w Γ ⊢[PRAAx]
      entry (cell (shiftTwo B) (var 1) (shiftTwo j)) (var 0) ≐ zero) :
    Γ ⊢[PRAAx] smithZeroColumn d B w j := by
  refine .allI (.impI (.allI (.impI ?_)))
  simpa only [zeroColumnContext, shiftTwo, Syn.shift, subst_cell, Syn.subst_var,
    Fin.succ_zero_eq_one] using coords

private def zeroColumnSyntax (d B w j : PTm k) : BFm k :=
  let cell' := cell (Syn.shift B) (var 0) (Syn.shift j)
  .all w (.all (Syn.shift d) (.eq (entry (Syn.shift cell') (var 0)) zero))

private theorem zero_column_syntax (d B w j : PTm k) :
    formula (zeroColumnSyntax d B w j) = smithZeroColumn d B w j := rfl

/-- A quantifier-free test for the exact selected original column. -/
def smithZeroColumnBit (d B w j : PTm k) : PTm k :=
  bit (zeroColumnSyntax (var 0) (var 1) (var 2) (var 3)) ![d,B,w,j]
ipra_subst smithZeroColumnBit [bit_subst]

theorem smith_zero_column_reflect (d B w j : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (smithZeroColumnBit d B w j ≐ one) (smithZeroColumn d B w j) := by
  simpa only [smithZeroColumnBit, zero_column_syntax, subst_smithZeroColumn, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] using
    bounded_reflection (Γ := Γ) (zeroColumnSyntax (var 0) (var 1) (var 2) (var 3)) ![d,B,w,j]

theorem smith_zero_column_bit_at_width (d B w w' j : PTm k)
    (eq : Γ ⊢[PRAAx] w ≐ w') (h : Γ ⊢[PRAAx] smithZeroColumnBit d B w j ≐ one) :
    Γ ⊢[PRAAx] smithZeroColumn d B w' j := by
  have width : Γ ⊢[PRAAx] smithZeroColumnBit d B w' j ≐ smithZeroColumnBit d B w j := by
    ipra_congr (smithZeroColumnBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl d, .eqRefl B, eq.eqSymm, .eqRefl j]
  exact (smith_zero_column_reflect d B w' j).iffMp (width.eqTrans h)

/-- The checked program invariant for one ambient original column:
whenever its address is gone, every active row there is zero. -/
def smithKilledColumn (P C p H A n U t j : PTm k) : Fm PTm k :=
  let d := width P
  let state := smithElimination P C p H A n U t
  let B := smithBasisPrefix P C p H A n U t
  let proj := residueMatrixProductRect P C B A n n
  neg (smithColumnLive P C p H A n U t j) ⟶ smithZeroColumnBit d proj (smithStateField state 1) j ≐ one

ipra_subst smithKilledColumn [subst_neg, subst_smithColumnLive, subst_smithZeroColumnBit, width,
  subst_fstT, subst_sndT, subst_smithElimination, subst_smithBasisPrefix, subst_residueMatrixProductRect,
  subst_smithStateField, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithKilledColumnTest
