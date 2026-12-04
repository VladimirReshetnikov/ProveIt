import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueRowMovement
import IPRADerivations.Foundations.RuntimePermutationDeletion

/-!
# The ordered rows preserved by moving a prescribed row to the end

The selected row travels to the end. Rows passed by the movement shift
left once, and all other rows keep their original cells.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowLayout

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr add_lt_left)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap
  (tau tau_before tau_left tau_right tau_after tau_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_before slot_after)
open HeckeColengthResidueRowPair (exchangeResidueRows exchange_residue_rows_cell_at)
open HeckeColengthResidueRowMovement
  (moveResidueRow subst_moveResidueRow move_residue_row_zero move_residue_row_succ move_residue_row_cells)

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def rowState (A B i s r c : PTm k) : Fm PTm k :=
  (cell B s c ≐ cell A i c) ⋏
    (((lt r i ⋎ lt s r) ⟶ cell B r c ≐ cell A r c) ⋏
      ((le i r ⋏ lt r s) ⟶ cell B r c ≐ cell A (succ r) c))

ipra_subst rowState [subst_cell, subst_le, subst_lt, ConciseIPRA.PTm.subst_succ]

private theorem cell_congr {A B r s : PTm k} (c : PTm k)
    (h : Γ ⊢[PRAAx] A ≐ B) (hr : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] cell A r c ≐ cell B s c :=
  entry_congr (entry_congr h hr) (.eqRefl c)

private theorem advance_rows (A m i t r c : PTm k)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c m)
    (active : Γ ⊢[PRAAx] lt (succ (i+t)) m)
    (old : Γ ⊢[PRAAx] rowState A (moveResidueRow A m i t) i (i+t) r c) :
    Γ ⊢[PRAAx] rowState A (moveResidueRow A m i (succ t)) i (i+succ t) r c := by
  let B := moveResidueRow A m i t
  let s := i+t
  let next := moveResidueRow A m i (succ t)
  let E := exchangeResidueRows B m s
  have move : Γ ⊢[PRAAx] next ≐ E := move_residue_row_succ A m i t
  have rowEq : Γ ⊢[PRAAx] i+succ t ≐ succ s := add_succ i t
  have lookup := (cell_congr c move (.eqRefl r)).eqTrans (exchange_residue_rows_cell_at B m s r c hr hc)
  have target : Γ ⊢[PRAAx] cell next (i+succ t) c ≐ cell A i c :=
    (cell_congr c move rowEq).eqTrans ((exchange_residue_rows_cell_at B m s (succ s) c active hc).eqTrans
      ((cell_congr c (.eqRefl B) (tau_right s)).eqTrans old.andE₁))
  refine .andI target (.andI (.impI ?_) (.impI ?_))
  · refine .orE Prf.hyp0 ?_ ?_
    · have prior : lt r i :: (lt r i ⋎ lt (i+succ t) r) :: Γ ⊢[PRAAx] lt r i := Prf.hyp0
      have keep := tau_before s r (lt_of_lt_of_le prior (le_add_right i t))
      exact lookup.wk.wk.eqTrans ((cell_congr c (.eqRefl B) keep).eqTrans
        (old.andE₂.andE₁.wk.wk.impE (.orI₁ prior)))
    · have later : lt (i+succ t) r :: (lt r i ⋎ lt (i+succ t) r) :: Γ ⊢[PRAAx] lt (i+succ t) r := Prf.hyp0
      have after : lt (i+succ t) r :: (lt r i ⋎ lt (i+succ t) r) :: Γ ⊢[PRAAx] lt (succ s) r :=
        lt_congr rowEq.wk.wk (.eqRefl r) later
      exact lookup.wk.wk.eqTrans ((cell_congr c (.eqRefl B) (tau_after s r after)).eqTrans
        (old.andE₂.andE₁.wk.wk.impE (.orI₂ (lt_of_le_of_lt (le_succ_self s) after))))
  · let Δ := (le i r ⋏ lt r (i+succ t)) :: Γ
    have passed : Δ ⊢[PRAAx] le i r ⋏ lt r (i+succ t) := Prf.hyp0
    have le : Δ ⊢[PRAAx] le r s := Order.le_of_lt_succ (lt_congr (.eqRefl r) rowEq.wk passed.andE₂)
    refine .orE (lt_or_eq_of_le le) ?_ ?_
    · have prior : lt r s :: Δ ⊢[PRAAx] lt r s := Prf.hyp0
      exact lookup.wk.wk.eqTrans ((cell_congr c (.eqRefl B) (tau_before s r prior)).eqTrans
        (old.andE₂.andE₂.wk.wk.impE (.andI passed.andE₁.wk prior)))
    · have here : (r ≐ s) :: Δ ⊢[PRAAx] r ≐ s := Prf.hyp0
      have brought := (tau_congr (.eqRefl s) here).eqTrans (tau_left s)
      have still : (r ≐ s) :: Δ ⊢[PRAAx] cell B (succ s) c ≐ cell A (succ s) c :=
        (move_residue_row_cells A m i (succ s) t c (le_refl (succ s)) active.wk.wk hc.wk.wk).andE₂
      exact lookup.wk.wk.eqTrans ((cell_congr c (.eqRefl B) brought).eqTrans
        (still.eqTrans (cell_congr c (.eqRefl A) (congrSucc here.eqSymm))))

private theorem moved_rows (A m i N r c : PTm k)
    (hN : Γ ⊢[PRAAx] lt (i+N) m) (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] rowState A (moveResidueRow A m i N) i (i+N) r c := by
  let A' := Syn.shift A
  let m' := Syn.shift m
  let i' := Syn.shift i
  let N' := Syn.shift N
  let r' := Syn.shift r
  let c' := Syn.shift c
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := rowState A' (moveResidueRow A' m' i' t) i' (i'+t) r' c'
  have atN : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N (by exact ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩) ?_ ?_
    · have start := move_residue_row_zero (Γ := Γ) A m i
      have base : Γ ⊢[PRAAx] rowState A (moveResidueRow A m i zero) i (i+zero) r c := by
        refine .andI (cell_congr c start (add_zero i)) (.andI (.impI (cell_congr c start.wk (.eqRefl r))) (.impI ?_))
        have h : (le i r ⋏ lt r (i+zero)) :: Γ ⊢[PRAAx] le i r ⋏ lt r (i+zero) := Prf.hyp0
        exact le_lt_absurd _ h.andE₁ (lt_congr (.eqRefl r) (add_zero i) h.andE₂)
      simpa only [I, A', m', i', r', c', t, subst_rowState, subst_moveResidueRow, PTm.subst_add,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt t N' :: I :: Γ.map Fm.shift
      have bound : Δ ⊢[PRAAx] lt (i'+N') m' := by
        simpa only [Δ, i', N', m', Syn.shift, PTm.subst_add] using (Order.shift_lt hN).wk.wk
      have active := lt_of_le_of_lt (add_lt_left i' (Prf.hyp0 : Δ ⊢[PRAAx] lt t N')) bound
      have step := advance_rows A' m' i' t r' c' (Order.shift_lt hr).wk.wk (Order.shift_lt hc).wk.wk
        active (Prf.hyp0.wk : Δ ⊢[PRAAx] I)
      simpa only [I, A', m', i', r', c', t, subst_rowState, subst_moveResidueRow, PTm.subst_add,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift] using step
  simpa only [I, A', m', i', r', c', t, subst_rowState, subst_moveResidueRow, PTm.subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atN

/-- The selected row is the last row of its bounded movement. -/
theorem moved_residue_last_row (A m i c : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (succ m)) (hc : Γ ⊢[PRAAx] lt c (succ m)) :
    Γ ⊢[PRAAx] cell (moveResidueRow A (succ m) i (monus m i)) m c ≐ cell A i c := by
  let N := monus m i
  let B := moveResidueRow A (succ m) i N
  have last : Γ ⊢[PRAAx] i+N ≐ m := (eq_add_of_le (Order.le_of_lt_succ hi)).eqSymm
  have live : Γ ⊢[PRAAx] lt m (succ m) := Order.lt_succ_of_le (le_refl m)
  have bound := lt_congr last.eqSymm (.eqRefl (succ m)) live
  exact (cell_congr c (.eqRefl B) last.eqSymm).eqTrans (moved_rows A (succ m) i N m c bound live hc).andE₁

/-- Before the last row, the actual moved table reads the ordered
deletion of the original selected row. -/
theorem moved_residue_other_row (A m i r c : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (succ m)) (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c (succ m)) :
    Γ ⊢[PRAAx] cell (moveResidueRow A (succ m) i (monus m i)) r c ≐ cell A (slot i r) c := by
  let N := monus m i
  have last : Γ ⊢[PRAAx] i+N ≐ m := (eq_add_of_le (Order.le_of_lt_succ hi)).eqSymm
  have bound := lt_congr last.eqSymm (.eqRefl (succ m)) (Order.lt_succ_of_le (le_refl m))
  have layout := moved_rows A (succ m) i N r c bound (lt_of_lt_of_le hr (le_succ_self m)) hc
  refine .orE (lt_or_le r i) ?_ ?_
  · have before : lt r i :: Γ ⊢[PRAAx] lt r i := Prf.hyp0
    exact (layout.andE₂.andE₁.wk.impE (.orI₁ before)).eqTrans
      (cell_congr c (.eqRefl A) (slot_before i r before).eqSymm)
  · have shifted : le i r :: Γ ⊢[PRAAx] le i r := Prf.hyp0
    have earlier : le i r :: Γ ⊢[PRAAx] lt r (i+N) := lt_congr (.eqRefl r) last.wk.eqSymm hr.wk
    exact (layout.andE₂.andE₂.wk.impE (.andI shifted earlier)).eqTrans
      (cell_congr c (.eqRefl A) (slot_after i r shifted).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowLayout
