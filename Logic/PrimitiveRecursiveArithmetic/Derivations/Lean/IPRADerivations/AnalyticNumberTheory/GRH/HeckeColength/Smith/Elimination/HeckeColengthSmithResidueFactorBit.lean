import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthNormalizedColumn
import IPRADerivations.Foundations.BoundedSyntax

/-! A finite test for the exact common scalar divisor of one residue vector. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithResidueFactorBit

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthNormalizedColumn (divisibleResidueRow)

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def factorSyntax (Q d b V : PTm k) : BFm k :=
  let x := entry (Syn.shift V) (var 0)
  .all d (.and (.le (succ x) (Syn.shift Q)) (.eq (rem x (Syn.shift b)) zero))

/-- Check that every live digit is both reduced and divisible by the
specified scalar. -/
def residueFactorBit (Q d b V : PTm k) : PTm k :=
  bit (factorSyntax (var 0) (var 1) (var 2) (var 3)) ![Q,d,b,V]
ipra_subst residueFactorBit [bit_subst]

/-- The bounded bit is equivalent to the existing source residue formula. -/
theorem residue_factor_bit_reflect (Q d b V : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (residueFactorBit Q d b V ≐ one) (divisibleResidueRow Q d b V) := by
  simpa only [residueFactorBit, factorSyntax, divisibleResidueRow, formula, BFm.le, lt, le, PTm.subst_monus,
    Fm.subst_all, Fm.subst_imp, Fm.subst_eq, Fm.subst_and, subst_le, subst_entry, Syn.shift,
    Syn.subst_var, Syn.up_zero, Syn.up_succ, Foundations.BoundedFormulas.subst_up_shift',
    subst_ap2, rem, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons] using
      bounded_reflection (Γ := Γ) (factorSyntax (var 0) (var 1) (var 2) (var 3)) ![Q,d,b,V]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithResidueFactorBit
