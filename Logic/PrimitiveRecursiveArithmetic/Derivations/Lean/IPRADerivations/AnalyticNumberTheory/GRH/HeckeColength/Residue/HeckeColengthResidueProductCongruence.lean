import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminant

/-! The literal determinant factors depend only on the original residue coordinates. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueProductCongruence

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthResidueAlgebra (productVector subst_productVector productFold subst_productFold product_fold_zero product_fold_succ)
open HeckeColengthResidueDeterminant (factorBody factorData subst_factorData factor_body_at productTerm)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices subst_equalResidueMatrices equal_residue_matrix_at)
open TerminalJetResidueProducts (equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 570000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Replacing every factor by any equal residues leaves the actual
folded product code identical. -/
theorem product_fold_congr_residues (f g : PTm 2) (q T D U N x y : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ equalResidues (Syn.shift q) (Syn.shift D)
      (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] productFold f q T D U N x ≐ productFold g q T D U N y := by
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let x' := Syn.shift x
  let y' := Syn.shift y
  let i : PTm (k+1) := var 0
  let I := productFold f q' T' D' U' i x' ≐ productFold g q' T' D' U' i y'
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have base := (product_fold_zero (Γ := Γ) f q T D U x).eqTrans (product_fold_zero g q T D U y).eqSymm
      simpa only [I, q', T', D', U', x', y', i, Fm.subst_eq, subst_productFold, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt i (Syn.shift N) :: I :: Γ.map Fm.shift
      let A := productFold f q' T' D' U' i x'
      let B := productFold g q' T' D' U' i y'
      let X := inst2 f i x'
      let Y := inst2 g i y'
      have prev : Δ ⊢[PRAAx] A ≐ B := Prf.hyp0.wk
      have factor : Δ ⊢[PRAAx] equalResidues q' D' X Y := h.allOpen.wk.wk.impE Prf.hyp0
      have first : Δ ⊢[PRAAx] productVector q' T' D' A X ≐ productVector q' T' D' B X := by
        ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
          with [.eqRefl q', .eqRefl T', .eqRefl D', prev, .eqRefl X]
      have second := product_vector_congr_residues q' T' D' B X B Y
        ((Order.shift_one_le hq).wk.wk : Δ ⊢[PRAAx] le one q') (.allI (.impI (.eqRefl _))) factor
      have step := (product_fold_succ f q' T' D' U' i x').eqTrans
        (first.eqTrans (second.eqTrans (product_fold_succ g q' T' D' U' i y').eqSymm))
      simpa only [I, q', T', D', U', x', y', i, Fm.subst_eq, subst_productFold, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift] using step
  simpa only [I, q', T', D', U', x', y', i, Fm.subst_eq, subst_productFold, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using upto

/-- Each determinant permutation term agrees for two matrices whose
live coordinates represent the same residues. -/
theorem residue_product_term_congr (q T D U A B m s : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] equalResidueMatrices q D m A B) :
    Γ ⊢[PRAAx] productTerm q T D U A m s ≐ productTerm q T D U B m s := by
  refine product_fold_congr_residues factorBody factorBody q T D U m (factorData A m (wordCode m s))
    (factorData B m (wordCode m s)) hq (.allI (.impI ?_))
  let q' := Syn.shift q
  let D' := Syn.shift D
  let m' := Syn.shift m
  let A' := Syn.shift A
  let B' := Syn.shift B
  let s' := Syn.shift s
  let w := wordCode m' s'
  let i : PTm (k+1) := var 0
  let Δ := lt i m' :: Γ.map Fm.shift
  let r := digit m' w i
  let x := inst2 factorBody i (factorData A' m' w)
  let y := inst2 factorBody i (factorData B' m' w)
  have same : Δ ⊢[PRAAx] equalResidueMatrices q' D' m' A' B' := by
    simpa only [Δ, q', D', m', A', B', Fm.shift, Syn.shift, subst_equalResidueMatrices] using h.shift.wk
  have hi : Δ ⊢[PRAAx] lt i m' := Prf.hyp0
  have agree := equal_residue_matrix_at q' D' m' A' B' r i same (digit_bound m' w i hi) hi
  have fx : Δ ⊢[PRAAx] x ≐ cell A' r i := factor_body_at A' m' w i
  have fy : Δ ⊢[PRAAx] y ≐ cell B' r i := factor_body_at B' m' w i
  let Φ : Fm PTm 4 := equalResidues (var 0) (var 1) (var 2) (var 3)
  have before : Δ ⊢[PRAAx] Φ.subst ![q',D',cell A' r i,cell B' r i] := by
    simpa only [Φ, TerminalJetResidueProducts.subst_equalResidues, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using agree
  have transported := Prf.eqSubst Φ ![q',D',cell A' r i,cell B' r i] ![q',D',x,y]
    (fun j => by fin_cases j <;> first | exact fx.eqSymm | exact fy.eqSymm | exact .eqRefl _) before
  simpa only [Δ, q', D', m', A', B', s', w, i, r, x, y, Syn.shift, subst_wordCode, subst_factorData,
    Φ, TerminalJetResidueProducts.subst_equalResidues, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using transported

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueProductCongruence
