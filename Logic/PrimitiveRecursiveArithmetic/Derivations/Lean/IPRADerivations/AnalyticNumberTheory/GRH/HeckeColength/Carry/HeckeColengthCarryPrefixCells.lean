import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryPrefix

/-!
# Cell readback for the completed unscaled Hecke carry

Each nonpivot row receives exactly its original selected multiplier.
The pivot stays unchanged until the separate scaling operation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryPrefixCells

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthPivotMatrix (sourceColumn)
open HeckeColengthPivotSelection (choosePivot carryColumn)
open HeckeColengthCarryShear
  (shearedRow subst_shearedRow sheared_row_target_at sheared_row_other_at)
open HeckeColengthCarryPrefix
  (carryShearPrefix fixedCarryShearPrefix subst_fixedCarryShearPrefix fixed_carry_shear_prefix_zero
    fixed_carry_shear_prefix_at_pivot fixed_carry_shear_prefix_at_nonpivot)

set_option autoImplicit false
set_option maxHeartbeats 580000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def correctedCell (P C A B p i j : PTm k) : PTm k :=
  let K := cell B i p
  sumVector (modulus P) (width P) (cell A i j)
    (productVector (modulus P) (productTable P C) (width P) K (cell A p j))

ipra_subst correctedCell [subst_cell, subst_sumVector, subst_productVector,
  modulus, width, subst_fstT, subst_sndT, subst_productTable]

private def cellState (P C A B m p t i j : PTm k) : Fm PTm k :=
  let M := fixedCarryShearPrefix P C A B m p t
  (cell M p j ≐ cell A p j) ⋏
    ((le t i ⟶ cell M i j ≐ cell A i j) ⋏
      ((lt i t ⋏ neg (i ≐ p)) ⟶ cell M i j ≐ correctedCell P C A B p i j))

ipra_subst cellState [subst_fixedCarryShearPrefix, subst_cell, subst_le, subst_lt, subst_neg, subst_correctedCell]

private theorem cell_table_congr {A B : PTm k} (i j : PTm k) (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] cell A i j ≐ cell B i j :=
  entry_congr (entry_congr h (.eqRefl i)) (.eqRefl j)

private theorem next_unchanged_cell (P C A B m p t i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hnt : Γ ⊢[PRAAx] neg (i ≐ t)) :
    Γ ⊢[PRAAx] cell (fixedCarryShearPrefix P C A B m p (succ t)) i j ≐
      cell (fixedCarryShearPrefix P C A B m p t) i j := by
  let M := fixedCarryShearPrefix P C A B m p t
  refine .orE (eq_or_ne t p) ?_ ?_
  · exact cell_table_congr i j (fixed_carry_shear_prefix_at_pivot P C A B m p t Prf.hyp0)
  · exact (cell_table_congr i j (fixed_carry_shear_prefix_at_nonpivot P C A B m p t Prf.hyp0)).eqTrans
      (sheared_row_other_at (modulus P) (productTable P C) (width P) M (cell B t p) m t p i j hi.wk hj.wk hnt.wk)

private theorem next_pivot_cell (P C A B m p t j : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m) (hj : Γ ⊢[PRAAx] lt j m) :
      Γ ⊢[PRAAx] cell (fixedCarryShearPrefix P C A B m p (succ t)) p j ≐
      cell (fixedCarryShearPrefix P C A B m p t) p j := by
  refine .orE (eq_or_ne t p) ?_ ?_
  · exact cell_table_congr p j (fixed_carry_shear_prefix_at_pivot P C A B m p t Prf.hyp0)
  · exact next_unchanged_cell P C A B m p t p j hp.wk hj.wk (Order.ne_symm Prf.hyp0)

private theorem next_target_cell (P C A B m p t i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (he : Γ ⊢[PRAAx] i ≐ t)
    (hne : Γ ⊢[PRAAx] neg (i ≐ p))
    (old : Γ ⊢[PRAAx] cellState P C A B m p t i j) :
    Γ ⊢[PRAAx] cell (fixedCarryShearPrefix P C A B m p (succ t)) i j ≐ correctedCell P C A B p i j := by
  let M := fixedCarryShearPrefix P C A B m p t
  let q := modulus P
  let T := productTable P C
  let D := width P
  have htp : Γ ⊢[PRAAx] neg (t ≐ p) := .impI (hne.wk.impE (he.wk.eqTrans Prf.hyp0))
  have actual : Γ ⊢[PRAAx] shearedRow q T D M (cell B t p) m t p ≐ shearedRow q T D M (cell B i p) m i p := by
    ipra_congr (shearedRow (var 0) (var 1) (var 2) (var 3)
      (cell (var 4) (var 5) (var 6)) (var 7) (var 5) (var 6) : PTm 8)
      with [.eqRefl q, .eqRefl T, .eqRefl D, .eqRefl M, .eqRefl B, he.eqSymm, .eqRefl p, .eqRefl m]
  have step := (fixed_carry_shear_prefix_at_nonpivot P C A B m p t htp).eqTrans actual
  have value := (cell_table_congr i j step).eqTrans (sheared_row_target_at q T D M (cell B i p) m i p j hi hj)
  have unchanged := old.andE₂.andE₁.impE (le_congr he (.eqRefl i) (le_refl i))
  refine value.eqTrans ?_
  unfold correctedCell
  ipra_congr (sumVector (var 0) (var 1) (var 2) (productVector (var 0) (var 3) (var 1) (var 4) (var 5)) : PTm 6)
    with [.eqRefl q, .eqRefl D, unchanged, .eqRefl T, .eqRefl (cell B i p), old.andE₁]

private theorem advance_cells (P C A B m p t i j : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (old : Γ ⊢[PRAAx] cellState P C A B m p t i j) :
    Γ ⊢[PRAAx] cellState P C A B m p (succ t) i j := by
  refine .andI ((next_pivot_cell P C A B m p t j hp hj).eqTrans old.andE₁) (.andI (.impI ?_) (.impI ?_))
  · have later : le (succ t) i :: Γ ⊢[PRAAx] lt t i := Prf.hyp0
    have diff := Order.ne_symm (Common.ne_of_lt later)
    exact (next_unchanged_cell P C A B m p t i j hi.wk hj.wk diff).eqTrans
      (old.andE₂.andE₁.wk.impE (le_of_lt later))
  · let Δ := (lt i (succ t) ⋏ neg (i ≐ p)) :: Γ
    have done : Δ ⊢[PRAAx] lt i (succ t) ⋏ neg (i ≐ p) := Prf.hyp0
    refine .orE (lt_or_eq_of_le (Order.le_of_lt_succ done.andE₁)) ?_ ?_
    · exact (next_unchanged_cell P C A B m p t i j hi.wk.wk hj.wk.wk (Common.ne_of_lt Prf.hyp0)).eqTrans
        (old.andE₂.andE₂.wk.wk.impE (.andI Prf.hyp0 done.andE₂.wk))
    · exact next_target_cell P C A B m p t i j hi.wk.wk hj.wk.wk Prf.hyp0 done.andE₂.wk old.wk.wk

private theorem prefix_cells (P C A B m p N i j : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cellState P C A B m p N i j := by
  let P' := Syn.shift P
  let C' := Syn.shift C
  let A' := Syn.shift A
  let B' := Syn.shift B
  let m' := Syn.shift m
  let p' := Syn.shift p
  let i' := Syn.shift i
  let j' := Syn.shift j
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := cellState P' C' A' B' m' p' t i' j'
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N (by exact ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩⟩⟩) ?_ ?_
    · have zeroStep := fixed_carry_shear_prefix_zero (Γ := Γ) P C A B m p
      have base : Γ ⊢[PRAAx] cellState P C A B m p zero i j :=
        .andI (cell_table_congr p j zeroStep) (.andI (.impI (cell_table_congr i j zeroStep.wk))
          (.impI (lt_irrefl i _ (lt_of_lt_of_le Prf.hyp0.andE₁ (zero_le i)))))
      simpa only [I, P', C', A', B', m', p', i', j', t, subst_cellState, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt t (Syn.shift N) :: I :: Γ.map Fm.shift
      have hp' : Δ ⊢[PRAAx] lt p' m' := (Order.shift_lt hp).wk.wk
      have step := advance_cells P' C' A' B' m' p' t i' j' hp' (Order.shift_lt hi).wk.wk (Order.shift_lt hj).wk.wk
        (Prf.hyp0.wk : Δ ⊢[PRAAx] I)
      simpa only [I, P', C', A', B', m', p', i', j', t, subst_cellState, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift] using step
  simpa only [I, P', C', A', B', m', p', i', j', t, subst_cellState, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using upto

/-- A processed nonpivot row already has its final corrected cell,
even when the bounded shear stops before the full ambient width. -/
theorem fixed_carry_shear_prefix_nonpivot_cell_at (P C A B m p t i j : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (done : Γ ⊢[PRAAx] lt i t) (hne : Γ ⊢[PRAAx] neg (i ≐ p)) :
    Γ ⊢[PRAAx] cell (fixedCarryShearPrefix P C A B m p t) i j ≐
      sumVector (modulus P) (width P) (cell A i j)
        (productVector (modulus P) (productTable P C) (width P) (cell B i p) (cell A p j)) :=
  (prefix_cells P C A B m p t i j hp hi hj).andE₂.andE₂.impE (.andI done hne)

/-- A bounded fixed shear preserves the pivot row at every prefix. -/
theorem fixed_carry_shear_prefix_pivot_cell_at (P C A B m p t j : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (fixedCarryShearPrefix P C A B m p t) p j ≐ cell A p j :=
  (prefix_cells P C A B m p t p j hp hp hj).andE₁

/-- At a nonpivot row, the full fixed shear adds the selected
coefficient times the original pivot row. -/
theorem fixed_carry_shear_nonpivot_cell_at (P C A B m p i j : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (i ≐ p)) :
    Γ ⊢[PRAAx] cell (fixedCarryShearPrefix P C A B m p m) i j ≐
      sumVector (modulus P) (width P) (cell A i j)
        (productVector (modulus P) (productTable P C) (width P) (cell B i p) (cell A p j)) :=
  fixed_carry_shear_prefix_nonpivot_cell_at P C A B m p m i j hp hi hj hi hne

/-- The full fixed shear keeps the original pivot row. -/
theorem fixed_carry_shear_pivot_cell_at (P C A B m p j : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (fixedCarryShearPrefix P C A B m p m) p j ≐ cell A p j :=
  fixed_carry_shear_prefix_pivot_cell_at P C A B m p m j hp hj

/-- The literal completed shear carries the same original nonpivot
row with its selected multiple of the original pivot row. -/
theorem carry_shear_nonpivot_cell_at (P C A a m c i j : PTm k)
    (hp : Γ ⊢[PRAAx] lt (choosePivot P C (sourceColumn A m c) m) m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (i ≐ choosePivot P C (sourceColumn A m c) m)) :
    let p := choosePivot P C (sourceColumn A m c) m
    let K := cell (carryColumn P C A a m c) i p
    Γ ⊢[PRAAx] cell (carryShearPrefix P C A a m c m) i j ≐
      sumVector (modulus P) (width P) (cell A i j)
        (productVector (modulus P) (productTable P C) (width P) K (cell A p j)) :=
  fixed_carry_shear_nonpivot_cell_at P C A (carryColumn P C A a m c) m _ i j hp hi hj hne

/-- The pivot row of the literal completed shear is the original row,
ready for the separate scaling step. -/
theorem carry_shear_pivot_cell_at (P C A a m c j : PTm k)
    (hp : Γ ⊢[PRAAx] lt (choosePivot P C (sourceColumn A m c) m) m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    let p := choosePivot P C (sourceColumn A m c) m
    Γ ⊢[PRAAx] cell (carryShearPrefix P C A a m c m) p j ≐ cell A p j :=
  fixed_carry_shear_pivot_cell_at P C A (carryColumn P C A a m c) m _ j hp hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryPrefixCells
