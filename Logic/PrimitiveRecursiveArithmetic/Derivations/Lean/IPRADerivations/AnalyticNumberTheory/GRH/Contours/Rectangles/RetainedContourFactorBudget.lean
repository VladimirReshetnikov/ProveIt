import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourFoldPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedSignedGaussianResidual
import IPRADerivations.Core.SumLemmas

/-! # A computed reciprocal cap on the actual fixed contour arrays -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourFactorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RetainedContourFoldPrecision (columnBounds factorBounds)
open RetainedSignedGaussianResidual (integerCap integer_cap_bounded)
open GaussianRationalReciprocal (reciprocal subst_reciprocal)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def cellBody : PTm 2 :=
  integerCap (reciprocal (qsub (entry (sndT (var 1)) (var 0)) (fstT (var 1))))

private def cellData (r V : PTm n) : PTm n := pairT r V

private def columnBudget (R V M i : PTm n) : PTm n :=
  ap2 (sumF cellBody) M (cellData (entry R i) V)

private def columnData (R V M : PTm n) : PTm n := pairT R (pairT V M)

private def columnBody : PTm 2 :=
  columnBudget (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Sum the exact stored integer ceilings at every root and query.
The budget depends only on the fixed rectangle and returned split. -/
def factorBudget (R V M : PTm n) : PTm n :=
  one+ap2 (sumF columnBody) (length R) (columnData R V M)

ipra_subst cellData
ipra_subst columnBudget
ipra_subst columnData
ipra_subst factorBudget

private theorem cell_at (r V j : PTm n) :
    Γ ⊢[PRAAx] inst2 cellBody j (cellData r V) ≐ integerCap (reciprocal (qsub (entry V j) r)) := by
  simp only [inst2,cellBody,integerCap,GaussianL1.subst_norm1,GaussianRationalL1.subst_rawGaussian,
    subst_reciprocal,subst_qsub,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (integerCap (reciprocal (qsub (entry (var 0) (var 1)) (var 2))) : PTm 3)
    with [snd_pair r V,.eqRefl j,fst_pair r V] using [cellData,integerCap,GaussianL1.subst_norm1,
      GaussianRationalL1.subst_rawGaussian]

private theorem column_at (R V M i : PTm n) :
    Γ ⊢[PRAAx] inst2 columnBody i (columnData R V M) ≐ columnBudget R V M i := by
  simp only [inst2,columnBody,subst_columnBudget,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have vd := snd_pair (Γ := Γ) R (pairT V M)
  ipra_congr (columnBudget (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair R (pairT V M),vd.fstE,vd.sndE,.eqRefl i] using [columnData]

private theorem cap_at (R V M i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length R)) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] le (integerCap (reciprocal (qsub (entry V j) (entry R i)))) (factorBudget R V M) := by
  have cell := le_congr (cell_at (entry R i) V j) (.eqRefl (columnBudget R V M i))
    (term_le_sum cellBody hj : Γ ⊢[PRAAx]
      le (inst2 cellBody j (cellData (entry R i) V)) (columnBudget R V M i))
  have col := le_congr (column_at R V M i) (.eqRefl _)
    (term_le_sum (x := columnData R V M) columnBody hi)
  exact le_trans cell (le_trans col (le_add_left _ one))

private theorem column_bounds (R V M i B A : PTm n)
    (hA : Γ ⊢[PRAAx] le one A)
    (hp : Γ ⊢[PRAAx] le (A*factorBudget R V M) B)
    (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] columnBounds R V M i B A := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (s M) :: Γ.map Fm.shift
  let r := reciprocal (qsub (entry (s V) j) (entry (s R) (s i)))
  have hi' : Δ ⊢[PRAAx] lt (s i) (length (s R)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_lt,subst_length] using hi.shift.wk
  have hp' : Δ ⊢[PRAAx] le (s A*factorBudget (s R) (s V) (s M)) (s B) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,subst_factorBudget] using hp.shift.wk
  have hcap : Δ ⊢[PRAAx] le (integerCap r) (factorBudget (s R) (s V) (s M)) :=
    cap_at (s R) (s V) (s M) (s i) j hi' Prf.hyp0
  have pay : Δ ⊢[PRAAx] le (integerCap r*s A) (s B*one) :=
    le_congr (mul_comm _ _) (Common.mul_one_right _).eqSymm (le_trans (mul_le_mul_left (s A) hcap) hp')
  exact bounded_radius_mono r (integerCap r) one (s B) (s A)
    (le_refl _) (Order.shift_one_le hA).wk pay (integer_cap_bounded r)

/-- An explicit positive ceiling for all actual reciprocal cells in
any fixed arrays, with a caller-chosen rational denominator. -/
theorem factor_bounds_of_budget (R V M B A : PTm n)
    (hA : Γ ⊢[PRAAx] le one A)
    (hp : Γ ⊢[PRAAx] le (A*factorBudget R V M) B) :
    Γ ⊢[PRAAx] factorBounds R V M B A := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have hp' : Δ ⊢[PRAAx] le (s A*factorBudget (s R) (s V) (s M)) (s B) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,subst_factorBudget] using hp.shift.wk
  exact column_bounds (s R) (s V) (s M) i (s B) (s A) (Order.shift_one_le hA).wk hp' Prf.hyp0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourFactorBudget
