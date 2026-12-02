import IPRADerivations.Foundations.RuntimePermutationInverse

/-!
# Inversion count of an inverse permutation

An inversion at positions `i < j` is an inverse-word inversion at
positions `w[j] < w[i]`. Apply this correspondence under two genuine
natural finite sums.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Foundations.RuntimePermutationInverseParity

open_ipra
open RuntimePermutationWords (digit horizon permutationBit inversionBit inversions parity)
open RuntimePermutationInverse (inverse subst_inverse digit_inverse_left)
open RuntimeAdjacentPermutationSwap (doubleSum double_congr row_entry_at inversionTable inversion_table_at
  inversion_double_bridge bits_equal)
open RuntimePermutationSums (data subst_data reader reader_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def reversed (g : PTm 3) : PTm 3 := inst3 g (var 1) (var 0) (var 2)

private theorem reversed_at (g : PTm 3) (i j x : PTm n) :
    inst3 (reversed g) i j x = inst3 g j i x := by
  simp only [reversed,inst3,Syn.subst_subst]
  congr 1
  funext k
  fin_cases k <;> rfl

private theorem reverse_sum (g : PTm 3) (m x : PTm n) : Γ ⊢[PRAAx]
    doubleSum g m x ≐ doubleSum (reversed g) m x := by
  have bodies : rowB (reversed g) = colB g := by
    change inst3 (reversed g) (fstT (var 1)) (var 0) (sndT (var 1)) = _
    rw [reversed_at]
    rfl
  simpa only [doubleSum,oB,pB,bodies] using fubini (Γ := Γ) g m m x

private def digitAt (p i : PTm n) : PTm n := digit (sndT (fstT p)) (fstT (fstT p)) i
private def indexed (g : PTm 3) : PTm 3 := inst3 g (digitAt (var 2) (var 0))
  (digitAt (var 2) (var 1)) (sndT (var 2))
ipra_subst digitAt

private theorem indexed_at (g : PTm 3) (m w i j x : PTm n) : Γ ⊢[PRAAx]
    inst3 (indexed g) i j (data m w x) ≐ inst3 g (digit m w i) (digit m w j) x := by
  let p := data m w x
  have hm : Γ ⊢[PRAAx] sndT (fstT p) ≐ m := (congrSnd (fst_pair _ _)).eqTrans (snd_pair w m)
  have hw : Γ ⊢[PRAAx] fstT (fstT p) ≐ w := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have syntaxEq : inst3 (indexed g) i j p = inst3 g (digitAt p i) (digitAt p j) (sndT p) := by
    simp only [indexed,inst3,Syn.subst_subst,subst_digitAt,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    congr 1
    funext k
    fin_cases k <;> simp
  change Γ ⊢[PRAAx] inst3 (indexed g) i j p ≐ _
  rw [syntaxEq]
  exact congrInst3 g (RuntimeAdjacentPermutationSwap.digit_congr hm hw (.eqRefl i))
    (RuntimeAdjacentPermutationSwap.digit_congr hm hw (.eqRefl j)) (snd_pair (RuntimePermutationWords.data m w) x)

private theorem indexed_row (g : PTm 3) (m w i x : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (horizon m)) (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) : Γ ⊢[PRAAx]
    ap2 (sumF (rowB (indexed g))) m (pairT i (data m w x)) ≐
      ap2 (sumF (rowB g)) m (pairT (digit m w i) x) := by
  refine (sum_congr_bounded (rowB (indexed g)) (reader (rowB g)) _ _ m (.allI (.impI ?_))).eqTrans
    (RuntimePermutationSums.permutation_sum (rowB g) m w (pairT (digit m w i) x) hw hp)
  let m' := Syn.shift m
  let w' := Syn.shift w
  let i' := Syn.shift i
  let x' := Syn.shift x
  let j : PTm (n + 1) := var 0
  let Δ := lt j m' :: Γ.map Fm.shift
  have left := (row_entry_at (Γ := Δ) (indexed g) i' j (data m' w' x')).eqTrans
    (indexed_at g m' w' i' j x')
  have right := (reader_at (Γ := Δ) (rowB g) m' w' (pairT (digit m' w' i') x') j).eqTrans
    (row_entry_at g (digit m' w' i') (digit m' w' j) x')
  simpa only [Δ,m',w',i',x',j,Syn.shift,subst_pairT,subst_data,RuntimePermutationWords.subst_digit] using
    left.eqTrans right.eqSymm

private theorem indexed_sum (g : PTm 3) (m w x : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (horizon m)) (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) : Γ ⊢[PRAAx]
    doubleSum (indexed g) m (data m w x) ≐ doubleSum g m x := by
  refine (sum_congr_bounded (oB (indexed g)) (reader (oB g)) _ _ m (.allI (.impI ?_))).eqTrans
    (RuntimePermutationSums.permutation_sum (oB g) m w (pairT m x) hw hp)
  let m' := Syn.shift m
  let w' := Syn.shift w
  let x' := Syn.shift x
  let i : PTm (n + 1) := var 0
  let Δ := lt i m' :: Γ.map Fm.shift
  have ws : Δ ⊢[PRAAx] lt w' (horizon m') := by
    simpa only [Δ,m',w',i,Syn.shift,RuntimePermutationWords.subst_horizon] using (Order.shift_lt hw).wk
  have ps : Δ ⊢[PRAAx] permutationBit m' w' ≐ one := by
    simpa only [Δ,m',w',i,Fm.shift,Fm.subst_eq,RuntimePermutationWords.subst_permutationBit,Syn.shift,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hp.shift.wk
  have left := (oB_at (Γ := Δ) (indexed g) i m' (data m' w' x')).eqTrans (indexed_row g m' w' i x' ws ps)
  have right := (reader_at (Γ := Δ) (oB g) m' w' (pairT m' x') i).eqTrans (oB_at g (digit m' w' i) m' x')
  simpa only [Δ,m',w',x',i,Syn.shift,subst_pairT,subst_data] using left.eqTrans right.eqSymm

theorem inverse_inversion_at (m w i j : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] inversionBit m (inverse m w) (digit m w j) (digit m w i) ≐ inversionBit m w i j := by
  have ri := digit_inverse_left m w i hw hp hi
  have rj := digit_inverse_left m w j hw hp hj
  apply bits_equal _ _ (RuntimePermutationWords.inversion_cases _ _ _ _) (RuntimePermutationWords.inversion_cases _ _ _ _)
  refine .iffI (.impI ?_) (.impI ?_)
  · have h := (RuntimePermutationWords.inversion_reflection m (inverse m w) (digit m w j) (digit m w i)).iffMp
      (Prf.hyp0 (Γ := Γ))
    exact (RuntimePermutationWords.inversion_reflection m w i j).iffMpr
      (.andI (lt_congr ri.wk rj.wk h.andE₂) h.andE₁)
  · have h := (RuntimePermutationWords.inversion_reflection m w i j).iffMp (Prf.hyp0 (Γ := Γ))
    exact (RuntimePermutationWords.inversion_reflection m (inverse m w) (digit m w j) (digit m w i)).iffMpr
      (.andI h.andE₂ (lt_congr ri.wk.eqSymm rj.wk.eqSymm h.andE₁))

theorem inverse_inversions (m w : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) : Γ ⊢[PRAAx] inversions m (inverse m w) ≐ inversions m w := by
  let x := RuntimePermutationWords.data m (inverse m w)
  let original := RuntimePermutationWords.data m w
  have tableEq : Γ ⊢[PRAAx] RuntimeAdjacentPermutationSwap.tableEqual
      (indexed (reversed inversionTable)) inversionTable m (data m w x) original := by
    refine .allI (.impI (.allI (.impI ?_)))
    let m' := Syn.shift (Syn.shift m)
    let w' := Syn.shift (Syn.shift w)
    let i : PTm (n + 2) := var 1
    let j : PTm (n + 2) := var 0
    let Δ := lt j m' :: lt i m' :: (Γ.map Fm.shift).map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i m' := Prf.hyp1
    have hj : Δ ⊢[PRAAx] lt j m' := Prf.hyp0
    have ws : Δ ⊢[PRAAx] lt w' (horizon m') := by
      simpa only [Δ,m',w',j,i,Syn.shift,RuntimePermutationWords.subst_horizon] using (Order.shift_lt (Order.shift_lt hw)).wk.wk
    have ps : Δ ⊢[PRAAx] permutationBit m' w' ≐ one := by
      simpa only [Δ,m',w',j,i,Fm.shift,Fm.subst_eq,RuntimePermutationWords.subst_permutationBit,Syn.shift,
        ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hp.shift.shift.wk.wk
    have left := indexed_at (Γ := Δ) (reversed inversionTable) m' w' i j
      (RuntimePermutationWords.data m' (inverse m' w'))
    rw [reversed_at] at left
    have e := left.eqTrans ((inversion_table_at m' (inverse m' w') (digit m' w' j) (digit m' w' i)).eqTrans
      ((inverse_inversion_at m' w' i j ws ps hi hj).eqTrans (inversion_table_at m' w' i j).eqSymm))
    simpa only [Δ,m',w',i,j,x,original,Fm.shift,subst_lt,Syn.shift,Syn.subst_var,
      Fin.succ_zero_eq_one,List.map_cons,subst_data,RuntimePermutationWords.subst_data,subst_inverse] using e
  exact (inversion_double_bridge m (inverse m w)).eqSymm.eqTrans
    ((reverse_sum inversionTable m x).eqTrans
      ((indexed_sum (reversed inversionTable) m w x hw hp).eqSymm.eqTrans
        ((double_congr _ _ _ _ _ tableEq).eqTrans (inversion_double_bridge m w))))

theorem inverse_parity (m w : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) : Γ ⊢[PRAAx] parity m (inverse m w) ≐ parity m w :=
  congrAp1 parF (inverse_inversions m w hw hp)

end LeanProofs.IPRA.Foundations.RuntimePermutationInverseParity
