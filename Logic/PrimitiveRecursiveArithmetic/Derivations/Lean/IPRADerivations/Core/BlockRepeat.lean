import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Header
import IPRADerivations.Core.SumOrder

/-! Finite sums with a value repeated on each quotient block. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.BlockRepeat

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def repeatCell (f : PTm 2) : PTm 3 := inst2 f (var 0) (var 2)

private theorem repeat_cell_at (f : PTm 2) (i j x : PTm n) :
    inst3 (repeatCell f) i j x = inst2 f i x := by
  simp only [repeatCell,subst_inst2,inst3,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

private theorem repeat_row_at (f : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB (repeatCell f)) j (pairT i x) ≐ inst2 f i x := by
  rw [inst2_rowB,repeat_cell_at]
  exact congrInst2 f (fst_pair _ _) (snd_pair _ _)

private theorem repeat_block_at (f : PTm 2) (D i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (repeatCell f)) i (pairT D x) ≐ D*inst2 f i x := by
  refine (oB_at (repeatCell f) i D x).eqTrans ?_
  refine (sum_congr_bounded _ (var 1) (pairT i x) (inst2 f i x) D
    (.allI (.impI ?_))).eqTrans (sum_const_param D _)
  let sh (u : PTm n) := Syn.shift u
  let Δ := lt (var 0) (sh D) :: Γ.map Fm.shift
  rw [show inst2 (var 1) (var 0) (sh (inst2 f i x)) = sh (inst2 f i x) by simp [inst2]]
  simpa only [sh,Δ,Syn.shift,subst_pairT,subst_inst2] using
    (repeat_row_at (Γ := Δ) f (sh i) (var 0) (sh x))

private theorem sum_repeat (f : PTm 2) (Q D x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ap2 (sumF (LeanProofs.IPRA.BlockSum.flatB (repeatCell f))) (Q*D) (pairT D x) ≐
      D*ap2 (sumF f) Q x := by
  refine (LeanProofs.IPRA.BlockSum.flatten (repeatCell f) (Common.pos_of_one_le hD)).eqTrans
    (sum_scale_bounded (oB (repeatCell f)) f Q D x (pairT D x) (.allI (.impI ?_)))
  let sh (u : PTm n) := Syn.shift u
  let Δ := lt (var 0) (sh Q) :: Γ.map Fm.shift
  simpa only [sh,Δ,Syn.shift,subst_pairT] using (repeat_block_at (Γ := Δ) f (sh D) (var 0) (sh x))

def repeatOffsetBody (f : PTm 2) : PTm 2 := offB (LeanProofs.IPRA.BlockSum.flatB (repeatCell f))

def repeatOffsetData (D A x : PTm n) : PTm n := pairT A (pairT D x)

ipra_subst repeatOffsetData

theorem repeat_offset_at (f : PTm 2) (D A x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (repeatOffsetBody f) j (repeatOffsetData D A x) ≐ inst2 f (quo (A+j) D) x := by
  unfold repeatOffsetBody repeatOffsetData
  refine (inst2_offB_pair (LeanProofs.IPRA.BlockSum.flatB (repeatCell f)) j A (pairT D x)).eqTrans ?_
  simpa only [repeat_cell_at] using LeanProofs.IPRA.BlockSum.flat_at (Γ := Γ) (repeatCell f) (A+j) D x

theorem sum_repeat_offset_le (f : PTm 2) (Q D A M x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le (A+M) (Q*D)) :
    Γ ⊢[PRAAx] le (ap2 (sumF (repeatOffsetBody f)) M (repeatOffsetData D A x))
      (D*ap2 (sumF f) Q x) := by
  let g := LeanProofs.IPRA.BlockSum.flatB (repeatCell f)
  let y := pairT D x
  have r : Γ ⊢[PRAAx] le (ap2 (sumF (repeatOffsetBody f)) M (repeatOffsetData D A x))
      (ap2 (sumF g) (A+M) y) :=
    le_congr (.eqRefl _) (sum_split g A M y).eqSymm (le_add_left _ _)
  have s : Γ ⊢[PRAAx] le (ap2 (sumF g) (A+M) y) (ap2 (sumF g) (Q*D) y) := by
    apply le_of_eq_add
    exact (congrAp2 (sumF g) (eq_add_of_le hM) (.eqRefl _)).eqTrans (sum_split g (A+M) _ y)
  exact le_congr (.eqRefl _) (sum_repeat f Q D x hD) (le_trans r s)

end LeanProofs.IPRA.BlockRepeat
