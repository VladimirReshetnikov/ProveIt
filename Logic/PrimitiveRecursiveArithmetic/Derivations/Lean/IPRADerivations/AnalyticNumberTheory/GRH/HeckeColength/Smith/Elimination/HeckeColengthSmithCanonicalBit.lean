import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithGuards
import IPRADerivations.Foundations.BoundedSyntax

/-! The canonical guard on the complete flattened Smith matrix is a
literal bounded test, suitable for quantifier-free induction. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithCanonicalBit

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthNormalizedColumn (divisibleSourceColumn divisibleResidueRow)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells subst_smithMatrixCells)

set_option autoImplicit false
set_option maxHeartbeats 730000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def canonicalSyntax (q d Z n : PTm k) : BFm k :=
  let x := entry (entry (Syn.shift (Syn.shift Z)) (var (Fin.succ 0))) (var 0)
  .all n (.all (Syn.shift d) (.and (.le (succ x) (Syn.shift (Syn.shift q))) (.eq (rem x one) zero)))

/-- Test reduced digits of every live row of the literal flattened table. -/
def canonicalTableBit (q d Z n : PTm k) : PTm k :=
  bit (canonicalSyntax (var 0) (var 1) (var 2) (var 3)) ![q,d,Z,n]
ipra_subst canonicalTableBit [bit_subst]

/-- The test reflects the actual retained reduced-input premise. -/
theorem canonical_table_bit_reflect (q d Z n : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (canonicalTableBit q d Z n ≐ one) (divisibleSourceColumn q d one Z n) := by
  simpa only [canonicalTableBit, canonicalSyntax, divisibleSourceColumn, divisibleResidueRow, formula, BFm.le,
    lt, le, PTm.subst_monus, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, Fm.subst_and, subst_le, subst_entry, Syn.shift,
    Syn.subst_var, Syn.up_zero, Syn.up_succ, Foundations.BoundedFormulas.subst_up_shift',
    subst_ap2, rem, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons] using
      bounded_reflection (Γ := Γ) (canonicalSyntax (var 0) (var 1) (var 2) (var 3)) ![q,d,Z,n]

/-- Test the input guard in the exact row-major matrix encoding. -/
def smithCanonicalBit (q d A n : PTm k) : PTm k := canonicalTableBit q d (smithMatrixCells A n) (n*n)
ipra_subst smithCanonicalBit [subst_canonicalTableBit, subst_smithMatrixCells, PTm.subst_mul]

/-- The matrix test is equivalent to the exact canonical source guard. -/
theorem smith_canonical_bit_reflect (q d A n : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (smithCanonicalBit q d A n ≐ one)
      (divisibleSourceColumn q d one (smithMatrixCells A n) (n*n)) :=
  canonical_table_bit_reflect q d (smithMatrixCells A n) (n*n)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithCanonicalBit
