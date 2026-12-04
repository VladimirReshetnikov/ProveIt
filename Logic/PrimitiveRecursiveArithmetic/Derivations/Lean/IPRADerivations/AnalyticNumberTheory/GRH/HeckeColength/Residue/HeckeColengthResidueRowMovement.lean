import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueRowPair

/-!
# Arbitrary repeated rows in the residue determinant

A bounded iteration exchanges adjacent rows to move the first of two
equal rows next to the second. The adjacent exchanges preserve whether
each literal determinant coordinate is zero.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowMovement

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr add_lt_left)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (tau_right tau_after)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueRowPair
  (exchangeResidueRows subst_exchangeResidueRows exchange_residue_rows_cell_at equalResidueRows
    subst_equalResidueRows residue_determinant_exchange_zero_iff residue_determinant_zero_of_adjacent_equal_rows)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def moveData (m i A : PTm k) : PTm k := pairT (pairT m i) A

ipra_subst moveData [subst_pairT]

private def moveBase : PTm 1 := sndT (var 0)

private def moveStep : PTm 3 :=
  exchangeResidueRows (var 1) (fstT (fstT (var 2))) (sndT (fstT (var 2)) + var 0)

/-- Perform (K) successive adjacent exchanges starting at row (i). -/
def moveResidueRow (A m i K : PTm k) : PTm k :=
  ap2 (rec2 moveBase moveStep) K (moveData m i A)

ipra_subst moveResidueRow [subst_ap2, subst_moveData]

theorem move_residue_row_zero (A m i : PTm k) :
    Γ ⊢[PRAAx] moveResidueRow A m i zero ≐ A := by
  refine (rec2_zero moveBase moveStep (moveData m i A)).eqTrans ?_
  simp only [moveBase, moveData, subst_sndT, Syn.subst_var]
  exact snd_pair (pairT m i) A

theorem move_residue_row_succ (A m i t : PTm k) :
    Γ ⊢[PRAAx] moveResidueRow A m i (succ t) ≐
      exchangeResidueRows (moveResidueRow A m i t) m (i+t) := by
  refine (rec2_succ moveBase moveStep t (moveData m i A)).eqTrans ?_
  simp only [moveStep, subst_exchangeResidueRows, subst_fstT, subst_sndT,
    PTm.subst_add, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp only [moveResidueRow, moveData, moveStep]
  have mi := fst_pair (Γ := Γ) (pairT m i) A
  ipra_congr (exchangeResidueRows (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl _, (congrFst mi).eqTrans (fst_pair m i),
      congrAdd ((congrSnd mi).eqTrans (snd_pair m i)) (.eqRefl t)]

private theorem cell_congr {A B r s : PTm k} (c : PTm k)
    (h : Γ ⊢[PRAAx] A ≐ B) (hr : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] cell A r c ≐ cell B s c :=
  entry_congr (entry_congr h hr) (.eqRefl c)

/-- Read the moved row and an untouched row to its right at a live column. -/
theorem move_residue_row_cells (A m i j K c : PTm k)
    (hK : Γ ⊢[PRAAx] le (succ (i+K)) j) (hj : Γ ⊢[PRAAx] lt j m) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] (cell (moveResidueRow A m i K) (i+K) c ≐ cell A i c) ⋏
      (cell (moveResidueRow A m i K) j c ≐ cell A j c) := by
  let A' := Syn.shift A
  let m' := Syn.shift m
  let i' := Syn.shift i
  let j' := Syn.shift j
  let K' := Syn.shift K
  let c' := Syn.shift c
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := (cell (moveResidueRow A' m' i' t) (i'+t) c' ≐ cell A' i' c') ⋏
    (cell (moveResidueRow A' m' i' t) j' c' ≐ cell A' j' c')
  have atK : Γ ⊢[PRAAx] I.subst (Syn.inst K) := by
    refine qfIndUpTo K ⟨trivial, trivial⟩ ?_ ?_
    · have move := move_residue_row_zero (Γ := Γ) A m i
      have base := Prf.andI (cell_congr c move (add_zero i)) (cell_congr c move (.eqRefl j))
      simpa only [I, A', m', i', j', c', t, Fm.subst_and, Fm.subst_eq, subst_cell,
        subst_moveResidueRow, PTm.subst_add, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt t K' :: I :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t K' := Prf.hyp0
      have ih : Δ ⊢[PRAAx] I := Prf.hyp0.wk
      have hK' : Δ ⊢[PRAAx] le (succ (i'+K')) j' := by
        simpa only [Δ, K', i', j', Fm.shift, Syn.shift, subst_le, PTm.subst_add,
          ConciseIPRA.PTm.subst_succ] using hK.shift.wk.wk
      have hj' : Δ ⊢[PRAAx] lt j' m' := (Order.shift_lt hj).wk.wk
      have hc' : Δ ⊢[PRAAx] lt c' m' := (Order.shift_lt hc).wk.wk
      let r := i'+t
      let B := moveResidueRow A' m' i' t
      have hSkip : Δ ⊢[PRAAx] le (succ (succ r)) j' :=
        le_trans (Order.succ_le_succ (add_lt_left i' ht)) hK'
      have hNext := lt_of_le_of_lt (le_trans (le_succ_self (succ r)) hSkip) hj'
      have move := move_residue_row_succ (Γ := Δ) A' m' i' t
      have moved := (cell_congr c' move (add_succ i' t)).eqTrans
        ((exchange_residue_rows_cell_at B m' r (succ r) c' hNext hc').eqTrans
          ((cell_congr c' (.eqRefl B) (tau_right r)).eqTrans ih.andE₁))
      have fixed := (cell_congr c' move (.eqRefl j')).eqTrans
        ((exchange_residue_rows_cell_at B m' r j' c' hj' hc').eqTrans
          ((cell_congr c' (.eqRefl B) (tau_after r j' hSkip)).eqTrans ih.andE₂))
      simpa only [Δ, I, A', m', i', j', K', c', t, Fm.subst_and, Fm.subst_eq, subst_cell,
        subst_moveResidueRow, PTm.subst_add, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using
        Prf.andI moved fixed
  simpa only [I, A', m', i', j', c', t, Fm.subst_and, Fm.subst_eq, subst_cell,
    subst_moveResidueRow, PTm.subst_add, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atK

private theorem determinant_table_congr (q T D U m l : PTm k) {A B : PTm k}
    (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ entry (residueDeterminant q T D U B m) l := by
  ipra_congr (entry (residueDeterminant (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) (var 6) : PTm 7)
    with [.eqRefl q, .eqRefl T, .eqRefl D, .eqRefl U, h, .eqRefl m, .eqRefl l]

/-- Moving a row through (K) live exchanges preserves detection of zero. -/
theorem move_residue_row_zero_iff (q T D U A m i K l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (hK : Γ ⊢[PRAAx] lt (i+K) m) :
    Γ ⊢[PRAAx] Fm.iff (entry (residueDeterminant q T D U A m) l ≐ zero)
      (entry (residueDeterminant q T D U (moveResidueRow A m i K) m) l ≐ zero) := by
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let A' := Syn.shift A
  let m' := Syn.shift m
  let i' := Syn.shift i
  let K' := Syn.shift K
  let l' := Syn.shift l
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := Fm.iff (entry (residueDeterminant q' T' D' U' A' m') l' ≐ zero)
    (entry (residueDeterminant q' T' D' U' (moveResidueRow A' m' i' t) m') l' ≐ zero)
  have atK : Γ ⊢[PRAAx] I.subst (Syn.inst K) := by
    refine qfIndUpTo K ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ ?_ ?_
    · have eq := determinant_table_congr q T D U m l (move_residue_row_zero (Γ := Γ) A m i)
      have base : Γ ⊢[PRAAx] Fm.iff (entry (residueDeterminant q T D U A m) l ≐ zero)
          (entry (residueDeterminant q T D U (moveResidueRow A m i zero) m) l ≐ zero) :=
        .iffI (.impI (eq.wk.eqTrans Prf.hyp0)) (.impI (eq.wk.eqSymm.eqTrans Prf.hyp0))
      simpa only [I, q', T', D', U', A', m', i', l', t, Fm.iff, Fm.subst_and, Fm.subst_imp, Fm.subst_eq,
        subst_entry, subst_residueDeterminant, subst_moveResidueRow, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt t K' :: I :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t K' := Prf.hyp0
      have ih : Δ ⊢[PRAAx] I := Prf.hyp0.wk
      have known : Δ ⊢[PRAAx] lt (i'+K') m' := by
        simpa only [Δ, i', K', m', Fm.shift, Syn.shift, PTm.subst_add, subst_lt] using hK.shift.wk.wk
      have active := lt_of_le_of_lt (add_lt_left i' ht) known
      have swapped := residue_determinant_exchange_zero_iff q' T' D' U' (moveResidueRow A' m' i' t) m' (i'+t) l'
        (Order.shift_one_le hq).wk.wk (Order.shift_lt hl).wk.wk active
      have eq := determinant_table_congr q' T' D' U' m' l' (move_residue_row_succ (Γ := Δ) A' m' i' t)
      have step := Prf.iffI (Prf.impI (eq.wk.eqTrans (swapped.wk.iffMp (ih.wk.iffMp Prf.hyp0))))
        (Prf.impI (ih.wk.iffMpr (swapped.wk.iffMpr (eq.wk.eqSymm.eqTrans Prf.hyp0))))
      simpa only [Δ, I, q', T', D', U', A', m', i', K', l', t, Fm.iff, Fm.subst_and, Fm.subst_imp,
        Fm.subst_eq, subst_entry, subst_residueDeterminant, subst_moveResidueRow, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift] using step
  simpa only [I, q', T', D', U', A', m', i', l', t, Fm.iff, Fm.subst_and, Fm.subst_imp, Fm.subst_eq,
    subst_entry, subst_residueDeterminant, subst_moveResidueRow, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atK

private theorem reversed_rows (A m i j : PTm k)
    (agree : Γ ⊢[PRAAx] equalResidueRows A m i j) :
    Γ ⊢[PRAAx] equalResidueRows A m j i :=
  .allI (.impI ((agree.allOpen.wk.impE Prf.hyp0).eqSymm))

private theorem residue_determinant_zero_of_ordered_equal_rows (q T D U A m i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j m)
    (agree : Γ ⊢[PRAAx] equalResidueRows A m i j) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ zero := by
  let K := monus j (succ i)
  let B := moveResidueRow A m i K
  let r := i+K
  have eq : Γ ⊢[PRAAx] succ r ≐ j := (succ_add i K).eqSymm.eqTrans (eq_add_of_le hij).eqSymm
  have hK : Γ ⊢[PRAAx] le (succ r) j := le_congr eq.eqSymm (.eqRefl j) (le_refl j)
  have hAdjacent : Γ ⊢[PRAAx] lt (succ r) m := lt_congr eq.eqSymm (.eqRefl m) hj
  have adjacent : Γ ⊢[PRAAx] equalResidueRows B m r (succ r) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let A' := Syn.shift A
    let m' := Syn.shift m
    let i' := Syn.shift i
    let j' := Syn.shift j
    let K' := Syn.shift K
    let c : PTm (k+1) := var 0
    have hK' : Δ ⊢[PRAAx] le (succ (i'+K')) j' := by
      simpa only [Δ, r, i', j', K', Fm.shift, Syn.shift, subst_le, PTm.subst_add,
        ConciseIPRA.PTm.subst_succ] using (Order.shift_le hK).wk
    have eq' : Δ ⊢[PRAAx] succ (i'+K') ≐ j' := by
      simpa only [Δ, r, i', j', K', Syn.shift, PTm.subst_add, ConciseIPRA.PTm.subst_succ] using (Order.shift_eq eq).wk
    have read := move_residue_row_cells A' m' i' j' K' c hK' (Order.shift_lt hj).wk
      (Prf.hyp0 : Δ ⊢[PRAAx] lt c m')
    have equal := agree.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt c m')
    have shifted := (cell_congr c (.eqRefl (moveResidueRow A' m' i' K')) eq').eqTrans read.andE₂
    simpa only [Δ, A', m', i', j', K', c, r, B, Syn.shift, subst_moveResidueRow, PTm.subst_add,
      ConciseIPRA.PTm.subst_succ] using read.andE₁.eqTrans (equal.eqTrans shifted.eqSymm)
  have vanishes := residue_determinant_zero_of_adjacent_equal_rows q T D U B m r l hq hl hAdjacent adjacent
  exact (move_residue_row_zero_iff q T D U A m i K l hq hl (le_trans (le_succ_self _) hAdjacent)).iffMpr vanishes

/-- The literal determinant coordinate vanishes whenever two distinct
live rows of the residue table agree. -/
theorem residue_determinant_zero_of_equal_rows (q T D U A m i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (agree : Γ ⊢[PRAAx] equalResidueRows A m i j) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ zero :=
  .orE (Order.lt_or_gt_of_ne hne)
    (residue_determinant_zero_of_ordered_equal_rows q T D U A m i j l hq.wk hl.wk Prf.hyp0 hj.wk agree.wk)
    (residue_determinant_zero_of_ordered_equal_rows q T D U A m j i l hq.wk hl.wk Prf.hyp0 hi.wk
      (reversed_rows A m i j agree).wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowMovement
