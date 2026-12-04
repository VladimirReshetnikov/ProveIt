import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.AggregateReading
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.SumOrder
import IPRADerivations.Foundations.RuntimePermutationPacking

/-!
# Ranks of selected terminal rows

The irrelevance of order in the terminal value-row test requires comparing
ordered row choices with their increasing representatives. For a coded row
choice, the rank of an entry counts the selected rows strictly below it.
We prove in the object theory that the rank of a selected row is below the
length and that ranks strictly preserve the row order. Distinct choices
therefore have rank vectors in the existing list of `N!` permutations.
Given a shared ranked readback of two choices, the position of their rank
vector in this list determines each selected entry.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowRanks

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode
  subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (tuple distinct range listed distinct_at subst_distinct position words encode encode_decode digit)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem spike_at (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB (one : PTm 2)) j (pairT i x) ≐ eqb i j := by
  rw [inst2_dB, show inst2 (one : PTm 2) j (sndT (pairT i x)) = one by simp [inst2]]
  exact (congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl _)) (.eqRefl _)).eqTrans (Common.mul_one_right _)

private theorem sum_lt_at (f g : PTm 2) (x y : PTm n) {i N : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))))
    (hs : Γ ⊢[PRAAx] lt (inst2 f i x) (inst2 g i y)) :
    Γ ⊢[PRAAx] lt (ap2 (sumF f) N x) (ap2 (sumF g) N y) := by
  let spike := dB (one : PTm 2)
  let z := pairT i zero
  have strict : Γ.map Fm.shift ⊢[PRAAx] lt (inst2 f (Syn.shift i) (Syn.shift x))
      (inst2 g (Syn.shift i) (Syn.shift y)) := by
    simpa only [Fm.shift, Syn.shift, subst_lt, subst_inst2] using hs.shift
  have compared := sum_le_params (PairedSum.mixB f spike) g (pairT x z) y N (.allI (.impI (by
    let j : PTm (n + 1) := var 0
    let Δ := lt j (Syn.shift N) :: Γ.map Fm.shift
    have weak := Prf.impE h.allOpen.wk Prf.hyp0
    rw [shift_pairT]
    refine le_congr (PairedSum.mix_at f spike _ _ _).eqSymm (.eqRefl _) ?_
    rw [show Syn.shift z = pairT (Syn.shift i) zero by simp [z, Syn.shift]]
    refine le_congr (congrAdd (.eqRefl _) (spike_at (Syn.shift i) j zero)).eqSymm (.eqRefl _) ?_
    refine .orE (eq_or_ne (Syn.shift i) j) ?_ ?_
    · have same : ((Syn.shift i ≐ j) :: Δ) ⊢[PRAAx] Syn.shift i ≐ j := Prf.hyp0
      have atJ := le_congr (congrSucc (congrInst2 f same (.eqRefl _)))
        (congrInst2 g same (.eqRefl _)) strict.wk.wk
      exact le_congr ((succ_eq_add_one _).eqTrans (congrAdd (.eqRefl _) (eqb_of_eq same).eqSymm))
        (.eqRefl _) atJ
    · have different : (neg (Syn.shift i ≐ j) :: Δ) ⊢[PRAAx] neg (Syn.shift i ≐ j) := Prf.hyp0
      have off : (neg (Syn.shift i ≐ j) :: Δ) ⊢[PRAAx]
          inst2 f j (Syn.shift x) + eqb (Syn.shift i) j ≐ inst2 f j (Syn.shift x) :=
        (congrAdd (.eqRefl _) (eqb_of_ne different)).eqTrans (add_zero _)
      exact le_congr off.eqSymm (.eqRefl _) weak.wk)))
  have total := (sum_delta (one : PTm 2) hi : Γ ⊢[PRAAx]
    ap2 (sumF spike) N z ≐ inst2 (one : PTm 2) i zero)
  have oneAt : inst2 (one : PTm 2) i zero = one := by simp [inst2]
  rw [oneAt] at total
  exact le_congr ((PairedSum.sum_mix f spike N x z).eqTrans
    ((congrAdd (.eqRefl _) total).eqTrans (succ_eq_add_one _).eqSymm)) (.eqRefl _) compared

/-- The indicator that the selected row at position `i` is below a given row. -/
def belowB (rows : PTm 2) : PTm 2 :=
  leBit (succ (inst2 rows (var 0) (sndT (var 1)))) (fstT (var 1))

/-- Number of selected row indices strictly below `r`. -/
def rank (rows : PTm 2) (N r x : PTm n) : PTm n := ap2 (sumF (belowB rows)) N (pairT r x)

theorem below_at (rows : PTm 2) (i r x : PTm n) :
    Γ ⊢[PRAAx] inst2 (belowB rows) i (pairT r x) ≐ leBit (succ (inst2 rows i x)) r := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT r x] (belowB rows) ≐ _
  simp only [belowB, leBit, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMonus (.eqRefl _) (congrMonus (congrSucc (congrInst2 rows (.eqRefl _) (snd_pair _ _)))
    (fst_pair _ _))

private theorem bit_mono (u a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (leBit u a) (leBit u b) := by
  refine .orE (lt_or_le a u) ?_ ?_
  · exact le_congr (leBit_of_lt Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)
  · exact le_congr (leBit_of_le Prf.hyp0).eqSymm (leBit_of_le (le_trans Prf.hyp0 h.wk)).eqSymm
      (le_refl _)

/-- An entry's rank is strictly below the tuple length because it does not count itself. -/
theorem rank_lt_length (rows : PTm 2) {i N x : PTm n} (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (rank rows N (inst2 rows i x) x) N := by
  let selected := inst2 rows i x
  have diagonal := (below_at (Γ := Γ) rows i selected x).eqTrans
    (leBit_of_lt (le_refl (succ selected)))
  have bound := sum_lt_at (belowB rows) (one : PTm 2) (pairT selected x) zero hi
    (.allI (.impI (by
      rw [shift_pairT, show inst2 (one : PTm 2) (var 0 : PTm (n + 1)) (Syn.shift (zero : PTm n)) = one by simp [inst2]]
      exact le_congr (below_at rows _ _ _).eqSymm (.eqRefl _) (Common.monus_le_self _ _))))
    (le_congr (congrSucc diagonal).eqSymm
      (show Γ ⊢[PRAAx] one ≐ inst2 (one : PTm 2) i zero by
        simp only [inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        exact .eqRefl _) (le_refl one))
  exact le_congr (.eqRefl _) (sum_one_body N zero) bound

/-- When two selected rows differ, their ranks have the same strict order. -/
theorem rank_lt_of_row_lt (rows : PTm 2) {i j N x : PTm n} (hi : Γ ⊢[PRAAx] lt i N)
    (hij : Γ ⊢[PRAAx] lt (inst2 rows i x) (inst2 rows j x)) :
    Γ ⊢[PRAAx] lt (rank rows N (inst2 rows i x) x) (rank rows N (inst2 rows j x) x) := by
  let a := inst2 rows i x
  let b := inst2 rows j x
  have ordered : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift a) (Syn.shift b) := Order.shift_le (le_of_lt hij)
  have lower := (below_at (Γ := Γ) rows i a x).eqTrans (leBit_of_lt (le_refl (succ a)))
  have upper := (below_at (Γ := Γ) rows i b x).eqTrans (leBit_of_le hij)
  exact sum_lt_at (belowB rows) (belowB rows) (pairT a x) (pairT b x) hi
    (.allI (.impI (by
      rw [shift_pairT, shift_pairT]
      exact le_congr (below_at rows _ _ _).eqSymm (below_at rows _ _ _).eqSymm
        (bit_mono _ _ _ ordered.wk))))
    (le_congr (congrSucc lower).eqSymm upper.eqSymm (le_refl _))

/-- Read a selected row index from the coded sequence of chosen rows. -/
def selectedRowB : PTm 2 := entry (var 1) (var 0)

private theorem selected_row_at (P i : PTm n) : inst2 selectedRowB i P = entry P i := by
  simp [selectedRowB, inst2]

ipra_subst rank [subst_ap2, subst_pairT]

private def rankB : PTm 2 :=
  rank selectedRowB (fstT (var 1)) (entry (sndT (var 1)) (var 0)) (sndT (var 1))

/-- The coded vector of ranks of the first `N` entries of the selected row list. -/
def rankVector (P N : PTm n) : PTm n := sequence rankB N (pairT N P)

ipra_subst rankVector [subst_sequence, subst_pairT]

/-- Read a rank from the vector at any valid index. -/
theorem rank_vector_at (P : PTm n) {i N : PTm n} (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (rankVector P N) i ≐ rank selectedRowB N (entry P i) P := by
  refine (sequence_decode rankB hi).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT N P] rankB ≐ _
  simp only [rankB, subst_rank, subst_fstT, subst_sndT, subst_entry, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 (sumF (belowB selectedRowB)) (fst_pair _ _)
    (congrPairT (entry_congr (snd_pair _ _) (.eqRefl _)) (snd_pair _ _))

private theorem rank_entries_lt (P : PTm n) {i j N : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] lt (entry P i) (entry P j)) :
    Γ ⊢[PRAAx] lt (entry (rankVector P N) i) (entry (rankVector P N) j) := by
  have order := rank_lt_of_row_lt selectedRowB hi (by simpa only [selected_row_at] using h)
  exact lt_congr (rank_vector_at P hi).eqSymm (rank_vector_at P hj).eqSymm
    (by simpa only [selected_row_at] using order)

private theorem rank_entries_distinct (P : PTm n) {i j N : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] neg (entry P i ≐ entry P j)) :
    Γ ⊢[PRAAx] neg (entry (rankVector P N) i ≐ entry (rankVector P N) j) :=
  .orE (Order.lt_or_gt_of_ne h)
    (Common.ne_of_lt (rank_entries_lt P hi.wk hj.wk Prf.hyp0))
    (Order.ne_symm (Common.ne_of_lt (rank_entries_lt P hj.wk hi.wk Prf.hyp0)))

/-- Ranks of distinct selected entries form a permutation tuple of length `N`. -/
theorem rank_tuple (P N : PTm n) (h : Γ ⊢[PRAAx] distinct P N) :
    Γ ⊢[PRAAx] tuple (rankVector P N) N := by
  refine .andI (sequence_length _ _ _) (.andI ?_ ?_)
  · refine .allI (.impI ?_)
    let P' := Syn.shift P
    let N' := Syn.shift N
    have hi : (lt (var 0) N' :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
    have ltRank := rank_lt_length selectedRowB (x := P') hi
    have bound := lt_congr (rank_vector_at P' hi).eqSymm (.eqRefl _)
      (by simpa only [selected_row_at] using ltRank)
    simpa only [P', N', Syn.shift, subst_rankVector] using bound
  · refine .allI (.impI (.allI (.impI ?_)))
    let P' := Syn.shift (Syn.shift P)
    let N' := Syn.shift (Syn.shift N)
    let i : PTm (n + 2) := Syn.shift (var 0 : PTm (n + 1))
    let j : PTm (n + 2) := var 0
    let Δ := lt j i :: lt i N' :: (Γ.map Fm.shift).map Fm.shift
    have distinctRows : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] distinct P' N' := by
      simpa only [P', N', Fm.shift, Syn.shift, subst_distinct] using h.shift.shift
    have hi : Δ ⊢[PRAAx] lt i N' := Prf.hyp1
    have hj : Δ ⊢[PRAAx] lt j i := Prf.hyp0
    have rows := distinct_at P' N' i j distinctRows.wk.wk hi hj
    simpa only [Δ, P', N', i, j, Fm.shift, List.map_cons, subst_lt, Syn.shift, subst_rankVector] using
      rank_entries_distinct P' hi (lt_of_lt_of_le hj (le_of_lt hi)) rows

/-- Every rank order has a number below `N!` in the retained permutation list. -/
theorem rank_position_lt_factorial (P N : PTm n) (h : Γ ⊢[PRAAx] distinct P N) :
    Γ ⊢[PRAAx] lt (position (rankVector P N) N)
      (LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound.factorial N) ⋏
      (entry (words N) (position (rankVector P N) N) ≐ encode (rankVector P N) N) := by
  have found := listed _ _ (rank_tuple P N h)
  exact .andI (lt_congr (.eqRefl _) (LeanProofs.IPRA.Foundations.RuntimePermutationPacking.count_factorial N)
    found.andE₁) found.andE₂

/-- Equal positions in the permutation list give equal rank readbacks. -/
theorem rank_entry_of_position_eq (P Q : PTm n) {N i : PTm n}
    (hP : Γ ⊢[PRAAx] distinct P N) (hQ : Γ ⊢[PRAAx] distinct Q N)
    (h : Γ ⊢[PRAAx] position (rankVector P N) N ≐ position (rankVector Q N) N)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (rankVector P N) i ≐ entry (rankVector Q N) i := by
  have tp := rank_tuple P N hP
  have tq := rank_tuple Q N hQ
  have p := (listed _ _ tp).andE₂
  have q := (listed _ _ tq).andE₂
  have same := p.eqSymm.eqTrans ((entry_congr (.eqRefl _) h).eqTrans q)
  have digitEq : Γ ⊢[PRAAx]
      digit N (encode (rankVector P N) N) i ≐ digit N (encode (rankVector Q N) N) i :=
    congrAp2 remF (congrAp2 quoF same (.eqRefl _)) (.eqRefl _)
  exact (encode_decode _ _ _ tp.andE₂.andE₁ hi).eqSymm.eqTrans
    (digitEq.eqTrans (encode_decode _ _ _ tq.andE₂.andE₁ hi))

/-- The row list `S` reads back each selected entry of `P` at its rank. -/
def rankedReadback (P S N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    entry (Syn.shift S) (entry (Syn.shift (rankVector P N)) (var 0)) ≐ entry (Syn.shift P) (var 0))

private theorem ranked_readback_at (P S : PTm n) {N i : PTm n}
    (h : Γ ⊢[PRAAx] rankedReadback P S N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry S (entry (rankVector P N) i) ≐ entry P i := by
  have gate : Γ ⊢[PRAAx] lt i N ⟶ entry S (entry (rankVector P N) i) ≐ entry P i := by
    simpa only [rankedReadback, Fm.subst_imp, subst_lt, Fm.subst_eq, subst_entry,
      Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h.allE i
  exact .impE gate hi

/-- A shared ranked readback and a shared permutation position recover the same entries. -/
theorem entries_of_ranked_readback (P Q S : PTm n) {N i : PTm n}
    (hP : Γ ⊢[PRAAx] distinct P N) (hQ : Γ ⊢[PRAAx] distinct Q N)
    (rP : Γ ⊢[PRAAx] rankedReadback P S N) (rQ : Γ ⊢[PRAAx] rankedReadback Q S N)
    (h : Γ ⊢[PRAAx] position (rankVector P N) N ≐ position (rankVector Q N) N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] entry P i ≐ entry Q i :=
  (ranked_readback_at P S rP hi).eqSymm.eqTrans
    ((entry_congr (.eqRefl _) (rank_entry_of_position_eq P Q hP hQ h hi)).eqTrans
      (ranked_readback_at Q S rQ hi))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowRanks
