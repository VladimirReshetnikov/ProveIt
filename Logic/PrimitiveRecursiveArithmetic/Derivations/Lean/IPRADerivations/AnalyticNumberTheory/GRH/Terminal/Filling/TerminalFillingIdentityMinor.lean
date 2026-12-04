import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMinorAction
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalWeylCoefficientSplit
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant

/-!
# Exact identity specialization of a selected Weyl minor

Select the minor of the actual identity matrix, or act by the identity
on the actual matrix before selecting. Both calculations give the
original scalar determinants, with the selected row order intact.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingIdentityMinor

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (dot_column columnVector column_vector_at)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable identity_lookup)
open GaussianRationalRightInverseRank (identityCells identityRow identity_dot)
open GaussianRationalFiberVandermonde (delta subst_delta delta_canonical)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable subst_minorTable minor_at)
open TerminalWeylCoefficientSplit
  (identityMinor identityMinorTable subst_identityMinorTable identity_minor_lookup)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem original_identity_cells (b : PTm n) : Γ ⊢[PRAAx] identityCells (identityTable b) b := by
  unfold identityCells identityRow
  refine .allI (.impI (.allI (.impI ?_)))
  let b' := Syn.shift (Syn.shift b)
  let i : PTm (n+1+1) := var (Fin.succ 0)
  let j : PTm (n+1+1) := var 0
  let Δ := lt j b' :: (lt (var 0) (Syn.shift b) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i b' :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift b) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift b))).wk
  have e := identity_lookup (Γ := Δ) b' i j hi Prf.hyp0
  simpa only [Δ,b',i,j,Syn.shift,Syn.subst_var,subst_identityTable,subst_cell,subst_recode,subst_delta,subst_lt]
    using (recode_congr e).eqTrans (recode_eq _ (delta_canonical i j))

theorem identity_product_at (A b width i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j width) :
    Γ ⊢[PRAAx] cell (rightMap (identityTable b) A b b width) i j ≐ recode (cell A i j) := by
  let I := identityTable b
  exact (right_map_cell I A b b width i j hi hj).eqTrans
    ((dot_column I A b i j).eqSymm.eqTrans
      ((identity_dot I b (columnVector A b j) i (original_identity_cells b) hi).eqTrans
        (recode_congr (column_vector_at A b i j hi))))

/-- The tensor splitting entry is the selected minor of the actual identity action. -/
theorem selected_identity_minor (P Q b h : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P h b) (hq : Γ ⊢[PRAAx] selectionIn Q h b) :
    Γ ⊢[PRAAx] scalarDet (minorTable (identityTable b) P Q b h) h ≐ identityMinor P Q h := by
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
  have hP : Δ ⊢[PRAAx] selectionIn (sh P) (sh h) (sh b) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_selectionIn] using hp.shift.wk.shift.wk
  have hQ : Δ ⊢[PRAAx] selectionIn (sh Q) (sh h) (sh b) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_selectionIn] using hq.shift.wk.shift.wk
  have ip := selection_in_at hP hi
  have jq := selection_in_at hQ (Prf.hyp0 : Δ ⊢[PRAAx] lt j (sh h))
  have eq := (minor_at (identityTable (sh b)) (sh P) (sh Q) (sh b) (sh h) i j hi Prf.hyp0 ip).eqTrans
    ((recode_congr (identity_lookup (sh b) (entry (sh P) i) (entry (sh Q) j) ip jq)).eqTrans
      ((recode_eq _ (delta_canonical _ _)).eqTrans (identity_minor_lookup (sh P) (sh Q) (sh h) i j hi Prf.hyp0).eqSymm))
  simpa only [Δ,sh,i,j,Syn.shift,Syn.subst_var,subst_cell,subst_identityTable,subst_minorTable,
    subst_identityMinorTable,subst_valueEqual,subst_lt] using equal_values_of_recode_equal _ _ (recode_congr eq)

/-- The minor on the product with the identity has the value of the original selected minor. -/
theorem selected_identity_product (A P Q b h : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P h b) (hq : Γ ⊢[PRAAx] selectionIn Q h b) :
    Γ ⊢[PRAAx] scalarDet (minorTable (rightMap (identityTable b) A b b b) P Q b h) h ≐
      scalarDet (minorTable A P Q b h) h := by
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
  have hP : Δ ⊢[PRAAx] selectionIn (sh P) (sh h) (sh b) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_selectionIn] using hp.shift.wk.shift.wk
  have hQ : Δ ⊢[PRAAx] selectionIn (sh Q) (sh h) (sh b) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_selectionIn] using hq.shift.wk.shift.wk
  have ip := selection_in_at hP hi
  have jq := selection_in_at hQ (Prf.hyp0 : Δ ⊢[PRAAx] lt j (sh h))
  let Z := rightMap (identityTable (sh b)) (sh A) (sh b) (sh b) (sh b)
  have a := minor_at Z (sh P) (sh Q) (sh b) (sh h) i j hi Prf.hyp0 ip
  have z := identity_product_at (sh A) (sh b) (sh b) (entry (sh P) i) (entry (sh Q) j) ip jq
  have c := recode_eq (Γ := Δ) (recode (cell (sh A) (entry (sh P) i) (entry (sh Q) j)))
    (GaussianTranslatedNonconstant.recode_canonical _)
  have f := minor_at (sh A) (sh P) (sh Q) (sh b) (sh h) i j hi Prf.hyp0 ip
  have e := a.eqTrans ((recode_congr z).eqTrans (c.eqTrans f.eqSymm))
  simpa only [Δ,sh,i,j,Z,Syn.shift,Syn.subst_var,subst_cell,subst_identityTable,subst_minorTable,
    subst_rightMap,subst_valueEqual,subst_lt] using equal_values_of_recode_equal _ _ (recode_congr e)

theorem selected_identity_product_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (selectionIn (var 1) (var 4) (var 3) ⟶ selectionIn (var 2) (var 4) (var 3) ⟶
      scalarDet (minorTable (rightMap (identityTable (var 3)) (var 0) (var 3) (var 3) (var 3))
        (var 1) (var 2) (var 3) (var 4)) (var 4) ≐
        scalarDet (minorTable (var 0) (var 1) (var 2) (var 3) (var 4)) (var 4)) :=
  closeUniv 5 (.impI (.impI (selected_identity_product _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingIdentityMinor
