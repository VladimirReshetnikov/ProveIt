import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingIdentityMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialMinor

/-!
# Readback of the original grid specialization through selections

Matrix selection acts on raw variable labels before a Kronecker
substitution, and on the scalar matrix after it. These two original
finite calculations give the same minor.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSelectedSpecialization

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open GaussianRationalReciprocal (power subst_power)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingMinorAction (minorTable subst_minorTable minor_at selectionIn selection_in_at subst_selectionIn)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable scalar_at exponentAt)
open TerminalFillingIdentityMinor (selected_identity_product)
open GaussianScalarIdentityDeterminant (identityTable)
open GaussianRationalRightMapRank (rightMap)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def labelBody : PTm 3 :=
  cell (fstT (var 2)) (entry (fstT (sndT (var 2))) (var 0)) (entry (sndT (sndT (var 2))) (var 1))

/-- Select the original natural labels, with their original row and column order. -/
def selectLabels (E P Q h : PTm n) : PTm n := table labelBody h h (pairT E (pairT P Q))

ipra_subst selectLabels [subst_table,subst_pairT]

theorem selected_label_at (E P Q h i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (selectLabels E P Q h) i j ≐ cell E (entry P i) (entry Q j) := by
  refine (table_lookup labelBody h h (pairT E (pairT P Q)) i j hi hj).eqTrans ?_
  simp only [labelBody,subst_cell,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have tail := snd_pair (Γ := Γ) E (pairT P Q)
  ipra_congr (cell (var 0) (entry (var 1) (var 2)) (entry (var 3) (var 4)) : PTm 5)
    with [fst_pair E (pairT P Q),tail.fstE,.eqRefl i,tail.sndE,.eqRefl j]

/-- Specialize the original matrix and select, or select the raw labels and specialize. -/
theorem selected_specialization (E P Q b N h z : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P h N) (hq : Γ ⊢[PRAAx] selectionIn Q h N) :
    Γ ⊢[PRAAx] scalarDet (minorTable (scalarTable E b N z) P Q N h) h ≐
      scalarDet (scalarTable (selectLabels E P Q h) b h z) h := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let i : PTm (n+1+1) := var (Fin.succ 0)
  let j : PTm (n+1+1) := var 0
  let Δ := lt j (sh h) :: (lt (var 0) (Syn.shift h) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (sh h) :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift h) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift h))).wk
  have hj : Δ ⊢[PRAAx] lt j (sh h) := Prf.hyp0
  have hP : Δ ⊢[PRAAx] selectionIn (sh P) (sh h) (sh N) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_selectionIn] using hp.shift.wk.shift.wk
  have hQ : Δ ⊢[PRAAx] selectionIn (sh Q) (sh h) (sh N) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_selectionIn] using hq.shift.wk.shift.wk
  have ip := selection_in_at hP hi
  have jq := selection_in_at hQ hj
  let E' := selectLabels (sh E) (sh P) (sh Q) (sh h)
  let A := scalarTable (sh E) (sh b) (sh N) (sh z)
  let a := entry (sh P) i
  let c := entry (sh Q) j
  have left := (minor_at A (sh P) (sh Q) (sh N) (sh h) i j hi hj ip).eqTrans
    (recode_congr (scalar_at (sh E) (sh b) (sh N) (sh z) a c ip jq))
  have right := scalar_at E' (sh b) (sh h) (sh z) i j hi hj
  have ex : Δ ⊢[PRAAx] power (sh z) (exponentAt E' (sh b) i j) ≐ power (sh z) (exponentAt (sh E) (sh b) a c) := by
    unfold exponentAt
    ipra_congr (power (var 0) (pw (var 1) (var 2)) : PTm 3)
      with [.eqRefl (sh z),.eqRefl (sh b),selected_label_at (sh E) (sh P) (sh Q) (sh h) i j hi hj]
  have eq := left.eqTrans ((recode_eq _ (GaussianRationalReciprocal.power_canonical _ _)).eqTrans
    (ex.eqSymm.eqTrans right.eqSymm))
  simpa only [Δ,sh,i,j,E',A,Syn.shift,Syn.subst_var,subst_cell,subst_scalarTable,subst_selectLabels,
    subst_minorTable,subst_valueEqual,subst_lt] using equal_values_of_recode_equal _ _ (recode_congr eq)

/-- The acted column minor at the original identity compares directly with its selected labels. -/
theorem identity_selected_specialization_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (selectionIn (var 1) (var 5) (var 4) ⟶ selectionIn (var 2) (var 5) (var 4) ⟶
      scalarDet (minorTable (rightMap (identityTable (var 4)) (scalarTable (var 0) (var 3) (var 4) (var 6))
        (var 4) (var 4) (var 4)) (var 1) (var 2) (var 4) (var 5)) (var 5) ≐
      scalarDet (scalarTable (selectLabels (var 0) (var 1) (var 2) (var 5)) (var 3) (var 5) (var 6)) (var 5)) := by
  refine closeUniv 7 (.impI (.impI ?_))
  exact (selected_identity_product _ _ _ _ _ Prf.hyp1 Prf.hyp0).eqTrans
    (selected_specialization _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSelectedSpecialization
