import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceColumns
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationWidth
import IPRADerivations.Foundations.BoundedSyntax

/-! The literal tape of original column addresses stays strictly increasing
through each computed ordered deletion. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnOrder

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_bound slot_strict)
open HeckeColengthSmithBasisPrefix (smithBasisPivotColumn)
open HeckeColengthSmithElimination (smithElimination smithStateField subst_smithElimination subst_smithStateField)
open HeckeColengthSmithEliminationWidth (smith_elimination_width smith_elimination_width_succ)
open HeckeColengthSmithSourceColumns (smithColumnAdvance smithColumnPrefix
  subst_smithColumnPrefix subst_smithColumnAdvance smith_column_advance_at
  smith_column_prefix_zero_at smith_column_prefix_succ)

set_option autoImplicit false
set_option maxHeartbeats 870000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def strictBefore (columns j : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift j) ⟶
    lt (entry (Syn.shift columns) (var 0)) (entry (Syn.shift columns) (Syn.shift j)))
ipra_subst strictBefore [subst_lt, subst_entry, Syn.subst_shift, Syn.shift_subst]

/-- Active original addresses increase strictly in current slot order. -/
def strictColumns (columns n : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶ strictBefore (Syn.shift columns) (var 0))
ipra_subst strictColumns [subst_lt, subst_strictBefore, Syn.subst_shift, Syn.shift_subst]

private def strictSyntax (columns n : PTm k) : BFm k :=
  let src := Syn.shift (Syn.shift columns)
  .all n (.all (var 0) (BFm.lt (entry src (var 0)) (entry src (var (Fin.succ 0)))))

private def strictColumnsBit (columns n : PTm k) : PTm k :=
  bit (strictSyntax (var 0) (var 1)) ![columns,n]
ipra_subst strictColumnsBit [bit_subst]

private theorem strict_columns_reflect (columns n : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (strictColumnsBit columns n ≐ one) (strictColumns columns n) := by
  simpa only [strictColumnsBit, strictSyntax, strictColumns, strictBefore, formula, BFm.lt, BFm.le,
    lt, le, PTm.subst_monus, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_entry, Syn.shift,
    Syn.subst_var, Syn.up_zero, Syn.up_succ, Foundations.BoundedFormulas.subst_up_shift',
    one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons] using
    bounded_reflection (Γ := Γ) (strictSyntax (var 0) (var 1)) ![columns,n]

theorem strict_columns_at (columns n i j : PTm k)
    (order : Γ ⊢[PRAAx] strictColumns columns n) (hj : Γ ⊢[PRAAx] lt j n) (hij : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] lt (entry columns i) (entry columns j) := by
  have out : Γ ⊢[PRAAx] lt j n ⟶ strictBefore columns j := by
    ipra_simpa_inst [strictColumns, Fm.subst_imp, subst_lt, subst_strictBefore] using order.allE j
  have inside : Γ ⊢[PRAAx] lt i j ⟶ lt (entry columns i) (entry columns j) := by
    ipra_simpa_inst [strictBefore, Fm.subst_imp, subst_lt, subst_entry] using (out.impE hj).allE i
  exact inside.impE hij

/-- Address equality on one strictly increasing active tape determines the slot. -/
theorem strict_columns_injective (columns n i j : PTm k)
    (order : Γ ⊢[PRAAx] strictColumns columns n)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (same : Γ ⊢[PRAAx] entry columns i ≐ entry columns j) :
    Γ ⊢[PRAAx] i ≐ j := by
  refine .orE (lt_or_le i j) ?_ ?_
  · have inc := strict_columns_at columns n i j order.wk hj.wk Prf.hyp0
    exact lt_irrefl (entry columns i) _ (lt_congr (.eqRefl _) same.wk.eqSymm inc)
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ (Prf.hyp0.eqSymm)
    have inc := strict_columns_at (Γ := lt j i :: le j i :: Γ) columns n j i order.wk.wk hi.wk.wk Prf.hyp0
    exact lt_irrefl (entry columns j) _ (lt_congr (.eqRefl _) same.wk.wk inc)

/-- Surviving addresses have the same order as before the literal deletion. -/
theorem smith_column_advance_ordered (P p H state columns : PTm k)
    (width : Γ ⊢[PRAAx] smithStateField state 1 ≐ succ (pred (smithStateField state 1)))
    (order : Γ ⊢[PRAAx] strictColumns columns (smithStateField state 1)) :
    Γ ⊢[PRAAx] strictColumns (smithColumnAdvance P p H state columns) (pred (smithStateField state 1)) := by
  change Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (pred (smithStateField state 1))) ⟶
    .all (lt (var 0) (var (Fin.succ 0)) ⟶
      lt (entry (Syn.shift (Syn.shift (smithColumnAdvance P p H state columns))) (var 0))
        (entry (Syn.shift (Syn.shift (smithColumnAdvance P p H state columns))) (var (Fin.succ 0)))))
  refine .allI (.impI (.allI (.impI ?_)))
  let j₁ : PTm (k+1) := var 0
  let i : PTm (k+2) := var 0
  let j : PTm (k+2) := var (Fin.succ 0)
  let lift₂ := fun x : PTm k => Syn.shift (Syn.shift x)
  let P' := lift₂ P
  let p' := lift₂ p
  let H' := lift₂ H
  let state' := lift₂ state
  let cols := lift₂ columns
  let w := smithStateField state' 1
  let m := pred w
  let c := smithBasisPivotColumn P' p' H' state'
  let Δ₁ := lt j₁ (Syn.shift (pred (smithStateField state 1))) :: Γ.map Fm.shift
  let Δ := lt i j :: Δ₁.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j m := by
    simpa only [Δ, Δ₁, i, j, j₁, m, w, state', lift₂, Syn.shift, Syn.subst_var, PTm.subst_pred, subst_smithStateField] using
      (Order.shift_lt (Prf.hyp0 : Δ₁ ⊢[PRAAx] lt j₁ (Syn.shift (pred (smithStateField state 1))))).wk
  have hij : Δ ⊢[PRAAx] lt i j := Prf.hyp0
  have width' : Δ ⊢[PRAAx] w ≐ succ m := by
    simpa only [w, m, state', lift₂, Fm.shift, Syn.shift, Fm.subst_eq, subst_smithStateField,
      PTm.subst_pred, ConciseIPRA.PTm.subst_succ] using width.shift.wk.shift.wk
  have order' : Δ ⊢[PRAAx] strictColumns cols w := by
    simpa only [w, cols, state', lift₂, Fm.shift, Syn.shift, subst_strictColumns, subst_smithStateField] using
      order.shift.wk.shift.wk
  have hjOld := lt_congr (.eqRefl (slot c j)) width'.eqSymm (slot_bound m c j hj)
  have h := strict_columns_at cols w (slot c i) (slot c j) order' hjOld (slot_strict c i j hij)
  have readI := smith_column_advance_at P' p' H' state' cols i (lt_of_lt_of_le hij (le_of_lt hj))
  have readJ := smith_column_advance_at P' p' H' state' cols j hj
  simpa only [Δ, Δ₁, j₁, i, j, P', p', H', state', cols, lift₂, Syn.shift, subst_smithColumnAdvance] using
    lt_congr readI.eqSymm readJ.eqSymm h

private theorem smith_initial_columns_ordered (P C p H A n U : PTm k) :
    Γ ⊢[PRAAx] strictColumns (smithColumnPrefix P C p H A n U zero) n := by
  change Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift n) ⟶
    .all (lt (var 0) (var (Fin.succ 0)) ⟶
      lt (entry (Syn.shift (Syn.shift (smithColumnPrefix P C p H A n U zero))) (var 0))
        (entry (Syn.shift (Syn.shift (smithColumnPrefix P C p H A n U zero))) (var (Fin.succ 0)))))
  refine .allI (.impI (.allI (.impI ?_)))
  let j₁ : PTm (k+1) := var 0
  let i : PTm (k+2) := var 0
  let j : PTm (k+2) := var (Fin.succ 0)
  let lift₂ := fun x : PTm k => Syn.shift (Syn.shift x)
  let n' := lift₂ n
  let Δ₁ := lt j₁ (Syn.shift n) :: Γ.map Fm.shift
  let Δ := lt i j :: Δ₁.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j n' := by
    simpa only [Δ, Δ₁, i, j, j₁, n', lift₂, Syn.shift, Syn.subst_var] using
      (Order.shift_lt (Prf.hyp0 : Δ₁ ⊢[PRAAx] lt j₁ (Syn.shift n))).wk
  have hij : Δ ⊢[PRAAx] lt i j := Prf.hyp0
  have readI := smith_column_prefix_zero_at (lift₂ P) (lift₂ C) (lift₂ p) (lift₂ H) (lift₂ A) n' (lift₂ U) i
    (lt_of_lt_of_le hij (le_of_lt hj))
  have readJ := smith_column_prefix_zero_at (lift₂ P) (lift₂ C) (lift₂ p) (lift₂ H) (lift₂ A) n' (lift₂ U) j hj
  simpa only [Δ, Δ₁, j₁, i, j, n', lift₂, Syn.shift, subst_smithColumnPrefix, ConciseIPRA.PTm.subst_zero] using
    lt_congr readI.eqSymm readJ.eqSymm hij

private theorem strict_columns_bit_congr {X Y m n : PTm k} (columns : Γ ⊢[PRAAx] X ≐ Y)
    (width : Γ ⊢[PRAAx] m ≐ n) :
    Γ ⊢[PRAAx] strictColumnsBit X m ≐ strictColumnsBit Y n := by
  ipra_congr (strictColumnsBit (var 0) (var 1) : PTm 2) with [columns, width]

/-- The computed active tape is strictly increasing at every bounded stage. -/
theorem smith_column_prefix_ordered (P C p H A n U N : PTm k)
    (bound : Γ ⊢[PRAAx] le N n) :
    Γ ⊢[PRAAx] strictColumns (smithColumnPrefix P C p H A n U N)
      (smithStateField (smithElimination P C p H A n U N) 1) := by
  let P' := Syn.shift P
  let C' := Syn.shift C
  let p' := Syn.shift p
  let H' := Syn.shift H
  let A' := Syn.shift A
  let n' := Syn.shift n
  let U' := Syn.shift U
  let t : PTm (k+1) := var 0
  let cols := smithColumnPrefix P' C' p' H' A' n' U' t
  let state := smithElimination P' C' p' H' A' n' U' t
  let w := smithStateField state 1
  let I : Fm PTm (k+1) := strictColumnsBit cols w ≐ one
  have result : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · let start := smithColumnPrefix P C p H A n U zero
      have read := (smith_elimination_width (Γ := Γ) P C p H A n U zero).eqTrans (monus_zero n)
      have ini := (strict_columns_bit_congr (.eqRefl start) read).eqTrans
        ((strict_columns_reflect start n).iffMpr (smith_initial_columns_ordered P C p H A n U))
      simpa only [I, cols, state, w, P', C', p', H', A', n', U', t, start,
        Fm.subst_eq, subst_strictColumnsBit, subst_smithColumnPrefix, subst_smithStateField,
        subst_smithElimination, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using ini
    · refine .impI ?_
      let Δ := lt t (Syn.shift N) :: I :: Γ.map Fm.shift
      have live : Δ ⊢[PRAAx] lt t n' := lt_of_lt_of_le Prf.hyp0 (Order.shift_le bound).wk.wk
      have expand := smith_elimination_width_succ P' C' p' H' A' n' U' t live
      have prev := (strict_columns_reflect cols w).iffMp (Prf.hyp0.wk : Δ ⊢[PRAAx] I)
      have order := smith_column_advance_ordered P' p' H' state cols expand prev
      have width : Δ ⊢[PRAAx] smithStateField (smithElimination P' C' p' H' A' n' U' (succ t)) 1 ≐ pred w :=
        (smith_elimination_width P' C' p' H' A' n' U' (succ t)).eqTrans
          ((monus_succ n' t).eqTrans (congrPred (smith_elimination_width P' C' p' H' A' n' U' t).eqSymm))
      have next := (strict_columns_bit_congr (smith_column_prefix_succ P' C' p' H' A' n' U' t) width).eqTrans
        ((strict_columns_reflect (smithColumnAdvance P' p' H' state cols) (pred w)).iffMpr order)
      simpa only [I, cols, state, w, P', C', p', H', A', n', U', t, Fm.subst_eq, subst_strictColumnsBit,
        subst_smithColumnPrefix, subst_smithStateField, subst_smithElimination, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using next
  refine (strict_columns_reflect _ _).iffMp ?_
  simpa only [I, cols, state, w, P', C', p', H', A', n', U', t, Fm.subst_eq, subst_strictColumnsBit,
    subst_smithColumnPrefix, subst_smithStateField, subst_smithElimination, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnOrder
