import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMultiplicity

/-!
# Increasing terminal row words are fixed by rank ordering

In a strictly increasing row list, the terms counted in the rank of row i
are the positions below i. The existing rank readback and word
extensionality therefore fix every increasing bounded word.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowIncreasing

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct subst_distinct)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_cases all_reflect one_ne_zero)
open TerminalRowRanks (belowB below_at rank rankVector rank_vector_at selectedRowB)
open TerminalRowOrdering (byRank entry_at_rank)
open TerminalRowMultiplicity
  (digitRows subst_digitRows digit_rows_at rankedWord subst_rankedWord ranked_word_bound ranked_word_digit ranked_word_strict)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- All rows before i are smaller than row i. -/
def increasingFrom (P i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift i) ⟶ lt (entry (Syn.shift P) (var 0)) (entry (Syn.shift P) (Syn.shift i)))

/-- The entries of P through its first N rows are strictly increasing. -/
def increasingRows (P N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ increasingFrom (Syn.shift P) (var 0))

ipra_subst increasingFrom [Syn.subst_shift, Syn.shift_subst, subst_entry, subst_lt]
ipra_subst increasingRows [Syn.subst_shift, Syn.shift_subst, subst_increasingFrom, subst_lt]

/-- Compare two entries at increasing valid positions. -/
theorem increasing_at (P N : PTm n) {i j : PTm n}
    (h : Γ ⊢[PRAAx] increasingRows P N) (hij : Γ ⊢[PRAAx] lt i j)
    (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx] lt (entry P i) (entry P j) := by
  have outer : Γ ⊢[PRAAx] lt j N ⟶ increasingFrom P j := by
    ipra_simpa_inst [increasingRows, Fm.subst_imp, subst_lt, subst_increasingFrom] using h.allE j
  have inner : Γ ⊢[PRAAx] lt i j ⟶ lt (entry P i) (entry P j) := by
    ipra_simpa_inst [increasingFrom, Fm.subst_imp, subst_lt, subst_entry] using (Prf.impE outer hj).allE i
  exact .impE inner hij

/-- Increasing rows satisfy the distinctness predicate required by rank readback. -/
theorem increasing_distinct {P N : PTm n} (h : Γ ⊢[PRAAx] increasingRows P N) :
    Γ ⊢[PRAAx] distinct P N := by
  refine .allI (.impI ?_)
  have before := Prf.impE h.allOpen.wk Prf.hyp0
  refine .allI (.impI ?_)
  exact Order.ne_symm (Common.ne_of_lt (Prf.impE before.allOpen.wk Prf.hyp0))

private def beforeIndexB : PTm 2 := leBit (succ (var 0)) (var 1)

private theorem before_index_at (j i : PTm n) : inst2 beforeIndexB j i = leBit (succ j) i := by
  simp [inst2, beforeIndexB, leBit]

private theorem before_index_total {N i : PTm n} (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] ap2 (sumF beforeIndexB) N i ≐ i := by
  refine (sum_cut_at beforeIndexB hi (.allI ?_)).eqTrans ?_
  · rw [before_index_at]
    exact leBit_of_lt (Order.lt_succ_of_le (le_add_right _ _))
  refine (sum_congr_bounded beforeIndexB (one : PTm 2) i i i (.allI (.impI ?_))).eqTrans
    (sum_one_body i i)
  rw [before_index_at, show inst2 (one : PTm 2) (var 0) (Syn.shift i) = one by simp [inst2]]
  exact leBit_of_le Prf.hyp0

private theorem below_row_is_below_index (P N : PTm n) {i j : PTm n}
    (h : Γ ⊢[PRAAx] increasingRows P N) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 (belowB selectedRowB) j (pairT (entry P i) P) ≐ inst2 beforeIndexB j i := by
  rw [before_index_at]
  have read := below_at (Γ := Γ) selectedRowB j (entry P i) P
  have row : inst2 selectedRowB j P = entry P j := by simp [selectedRowB, inst2]
  rw [row] at read
  refine read.eqTrans (.orE (lt_or_le j i) ?_ ?_)
  · exact (leBit_of_le (increasing_at P N h.wk Prf.hyp0 hi.wk)).eqTrans (leBit_of_le Prf.hyp0).eqSymm
  · let Δ := le i j :: Γ
    have hle : Δ ⊢[PRAAx] le i j := Prf.hyp0
    have rows : Δ ⊢[PRAAx] le (entry P i) (entry P j) :=
      .orE (lt_or_eq_of_le hle) (le_of_lt (increasing_at P N h.wk.wk Prf.hyp0 hj.wk.wk))
        (le_congr (entry_congr (.eqRefl _) Prf.hyp0).eqSymm (.eqRefl _) (le_refl _))
    exact (leBit_of_lt (Order.lt_succ_of_le rows)).eqTrans
      (leBit_of_lt (Order.lt_succ_of_le hle)).eqSymm

/-- In a strictly increasing row sequence, the checked rank of row i is i. -/
theorem increasing_rank_entry (P N : PTm n) {i : PTm n}
    (h : Γ ⊢[PRAAx] increasingRows P N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (rankVector P N) i ≐ i := by
  refine (rank_vector_at P hi).eqTrans ?_
  have h' : Γ.map Fm.shift ⊢[PRAAx] increasingRows (Syn.shift P) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_increasingRows] using h.shift
  have cmp := sum_congr_bounded (Γ := Γ) (belowB selectedRowB) beforeIndexB
    (pairT (entry P i) P) i N (.allI (.impI (by
      simp only [shift_pairT, show Syn.shift (entry P i) = entry (Syn.shift P) (Syn.shift i) by
        simp only [Syn.shift, subst_entry]]
      exact below_row_is_below_index _ _ h'.wk (Order.shift_lt hi).wk Prf.hyp0)))
  exact cmp.eqTrans (before_index_total (le_of_lt hi))

/-- Rank ordering fixes every entry of an increasing row sequence. -/
theorem by_rank_increasing_entry (P N : PTm n) {i : PTm n}
    (h : Γ ⊢[PRAAx] increasingRows P N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (byRank P N) i ≐ entry P i :=
  (entry_congr (.eqRefl _) (increasing_rank_entry P N h hi)).eqSymm.eqTrans
    (entry_at_rank P (increasing_distinct h) hi)

/-- The rank word of a bounded word with strictly increasing digits is the
original word. -/
theorem ranked_word_fixed_of_increasing {b N a : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt a (pw b N))
    (h : Γ ⊢[PRAAx] increasingRows (digitRows b N a) N) :
    Γ ⊢[PRAAx] rankedWord b N a ≐ a := by
  refine word_ext hb (ranked_word_bound N a hb) ha ?_
  have rise : Γ.map Fm.shift ⊢[PRAAx] increasingRows
      (digitRows (Syn.shift b) (Syn.shift N) (Syn.shift a)) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_increasingRows, subst_digitRows] using h.shift
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  simp only [Syn.shift, subst_rankedWord]
  exact (ranked_word_digit (Order.shift_one_le hb).wk (increasing_distinct rise.wk) hi).eqTrans
    ((by_rank_increasing_entry _ _ rise.wk hi).eqTrans (digit_rows_at _ _ hi))


private def increasingPairB : PTm 2 :=
  leBit (succ (entry (sndT (var 1)) (var 0))) (entry (sndT (var 1)) (fstT (var 1)))

private theorem increasing_pair_at (P i j : PTm n) :
    Γ ⊢[PRAAx] inst2 increasingPairB j (pairT i P) ≐ leBit (succ (entry P j)) (entry P i) := by
  simp only [inst2, increasingPairB, leBit, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero,
    subst_entry, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMonus (.eqRefl _) (congrMonus (congrSucc (entry_congr (snd_pair i P) (.eqRefl _)))
    (entry_congr (snd_pair i P) (fst_pair i P)))

private theorem increasing_from_of_bit {P i : PTm n}
    (h : Γ ⊢[PRAAx] allB increasingPairB i (pairT i P) ≐ one) :
    Γ ⊢[PRAAx] increasingFrom P i := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift i) :: Γ.map Fm.shift
  let a := entry (Syn.shift P) (var 0)
  let b := entry (Syn.shift P) (Syn.shift i)
  have notZero : Δ ⊢[PRAAx] neg (inst2 increasingPairB (var 0) (Syn.shift (pairT i P)) ≐ zero) :=
    Prf.impE (all_reflect increasingPairB h).allOpen.wk Prf.hyp0
  rw [shift_pairT] at notZero
  have read := increasing_pair_at (Γ := Δ) (Syn.shift P) (Syn.shift i) (var 0)
  refine .orE (lt_or_le a b) Prf.hyp0 ?_
  exact .botE _ (Prf.impE notZero.wk (read.wk.eqTrans (leBit_of_lt (Order.lt_succ_of_le Prf.hyp0))))

private theorem bit_of_increasing_from {P i : PTm n} (h : Γ ⊢[PRAAx] increasingFrom P i) :
    Γ ⊢[PRAAx] allB increasingPairB i (pairT i P) ≐ one := by
  refine Foundations.BoundedReflection.all_intro increasingPairB (.allI (.impI ?_))
  rw [shift_pairT]
  let Δ := lt (var 0) (Syn.shift i) :: Γ.map Fm.shift
  have compare : Δ ⊢[PRAAx] lt (entry (Syn.shift P) (var 0)) (entry (Syn.shift P) (Syn.shift i)) :=
    Prf.impE h.allOpen.wk Prf.hyp0
  have read := (increasing_pair_at (Syn.shift P) (Syn.shift i) (var 0)).eqTrans (leBit_of_le compare)
  exact .impI (one_ne_zero _ (read.wk.eqSymm.eqTrans Prf.hyp0))

private def increasingEarlierB : PTm 2 := allB increasingPairB (var 0) (pairT (var 0) (var 1))

private theorem increasing_earlier_at (P i : PTm n) :
    inst2 increasingEarlierB i P = allB increasingPairB i (pairT i P) := by
  simp [inst2, increasingEarlierB, allB]

/-- The Boolean test for strict increase over all pairs of valid indices. -/
def increasingRowsBit (P N : PTm n) : PTm n := allB increasingEarlierB N P

ipra_subst increasingRowsBit [allB, subst_ap2]

theorem increasing_rows_bit_cases (P N : PTm n) :
    Γ ⊢[PRAAx] (increasingRowsBit P N ≐ zero) ⋎ (increasingRowsBit P N ≐ one) :=
  all_cases increasingEarlierB N P

private theorem increasing_rows_of_bit {P N : PTm n} (h : Γ ⊢[PRAAx] increasingRowsBit P N ≐ one) :
    Γ ⊢[PRAAx] increasingRows P N := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let z := pairT (var 0) (Syn.shift P)
  have notZero : Δ ⊢[PRAAx] neg (inst2 increasingEarlierB (var 0) (Syn.shift P) ≐ zero) :=
    Prf.impE (all_reflect increasingEarlierB h).allOpen.wk Prf.hyp0
  rw [increasing_earlier_at] at notZero
  have isOne : Δ ⊢[PRAAx] allB increasingPairB (var 0) z ≐ one :=
    .orE (all_cases increasingPairB (var 0) z) (.botE _ (Prf.impE notZero.wk Prf.hyp0)) Prf.hyp0
  exact increasing_from_of_bit isOne

private theorem bit_of_increasing_rows {P N : PTm n} (h : Γ ⊢[PRAAx] increasingRows P N) :
    Γ ⊢[PRAAx] increasingRowsBit P N ≐ one := by
  refine Foundations.BoundedReflection.all_intro increasingEarlierB (.allI (.impI ?_))
  rw [increasing_earlier_at]
  have before := Prf.impE h.allOpen.wk Prf.hyp0
  have bit := bit_of_increasing_from before
  exact .impI (one_ne_zero _ (bit.wk.eqSymm.eqTrans Prf.hyp0))

/-- The coded bounded Boolean test reflects strict row increase in iPRA. -/
theorem increasing_rows_bit_reflection (P N : PTm n) :
    Γ ⊢[PRAAx] ((increasingRowsBit P N ≐ one) ⟶ increasingRows P N) ⋏
      (increasingRows P N ⟶ (increasingRowsBit P N ≐ one)) :=
  .andI (.impI (increasing_rows_of_bit Prf.hyp0)) (.impI (bit_of_increasing_rows Prf.hyp0))

/-- The strictly increasing digit test for the original bounded row words. -/
def increasingWordBit (b N a : PTm n) : PTm n := increasingRowsBit (digitRows b N a) N

ipra_subst increasingWordBit [subst_increasingRowsBit, subst_digitRows]

/-- The coded digit test reflects exactly the increasing row condition. -/
theorem increasing_word_bit_reflection (b N a : PTm n) :
    Γ ⊢[PRAAx] ((increasingWordBit b N a ≐ one) ⟶ increasingRows (digitRows b N a) N) ⋏
      (increasingRows (digitRows b N a) N ⟶ (increasingWordBit b N a ≐ one)) :=
  increasing_rows_bit_reflection (digitRows b N a) N

/-- A bounded word passing the increasing digit test is fixed by ranking. -/
theorem ranked_word_fixed_of_increasing_bit {b N a : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt a (pw b N))
    (h : Γ ⊢[PRAAx] increasingWordBit b N a ≐ one) :
    Γ ⊢[PRAAx] rankedWord b N a ≐ a :=
  ranked_word_fixed_of_increasing hb ha (increasing_rows_of_bit h)


/-- The rank word of any distinct choice passes the increasing digit test. -/
theorem ranked_word_increasing_bit {b N a : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] distinct (digitRows b N a) N) :
    Γ ⊢[PRAAx] increasingWordBit b N (rankedWord b N a) ≐ one := by
  refine bit_of_increasing_rows (.allI (.impI (.allI (.impI ?_))))
  let b' := Syn.shift (Syn.shift b)
  let a' := Syn.shift (Syn.shift a)
  let N' := Syn.shift (Syn.shift N)
  let first := lt (var 0) (Syn.shift N)
  let j := Syn.shift (var 0 : PTm (n + 1))
  let Δ := lt (var 0) j :: first.shift :: (Γ.map Fm.shift).map Fm.shift
  have positive : Δ ⊢[PRAAx] le one b' := (Order.shift_one_le (Order.shift_one_le hb)).wk.wk
  have distinct' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] distinct (digitRows b' N' a') N' := by
    simpa only [b', a', N', Fm.shift, Syn.shift, subst_distinct, subst_digitRows] using hd.shift.shift
  have bound : (first :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have jBound : Δ ⊢[PRAAx] lt j N' := (Order.shift_lt bound).wk
  have order : Δ ⊢[PRAAx] lt (var 0) j := Prf.hyp0
  simpa only [Δ, first, j, b', a', N', List.map_cons, Syn.shift, Syn.subst_var, subst_digitRows, subst_rankedWord] using
    ranked_word_strict positive distinct'.wk.wk order jBound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowIncreasing
