import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowRanks
import IPRADerivations.Foundations.MixedRadix
import IPRADerivations.Foundations.RuntimePermutationSums
import IPRADerivations.Core.Permutation

/-!
# Recovering selected rows in rank order

The row at a given rank is computed by summing the selected entries marked
by that rank. The distinctness of the permutation ranks identifies a unit
spike at each input position. The computed list therefore reads back each
original selected row at its own rank. Every rank has a selected entry,
and ranks preserve the strict order of those entries. The rank-indexed
list is thus increasing and contains exactly the original selected rows.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowOrdering

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (tuple subst_tuple distinct distinct_at range_at subst_distinct position encode subst_encode encode_bound encode_decode
    checker_reflection encoded_tuple)
open LeanProofs.IPRA.Foundations.RuntimePermutationSums
  (reader data read reader_at read_congr subst_data permutation_sum)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB nB exB wit ex_cases ex_none ex_elim one_ne_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (eq_of_eqb_ne)
open TerminalRowRanks (rankVector subst_rankVector rank_tuple rankedReadback selectedRowB rank_lt_of_row_lt rank_vector_at
  rank_entry_of_position_eq)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem entry_eqb_of_distinct (V : PTm n) {N i j : PTm n}
    (h : Γ ⊢[PRAAx] distinct V N) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] eqb (entry V i) (entry V j) ≐ eqb i j := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · have he : ((i ≐ j) :: Γ) ⊢[PRAAx] i ≐ j := Prf.hyp0
    exact (eqb_of_eq (entry_congr (.eqRefl _) he)).eqTrans (eqb_of_eq he).eqSymm
  · have hn : (neg (i ≐ j) :: Γ) ⊢[PRAAx] neg (i ≐ j) := Prf.hyp0
    have different : (neg (i ≐ j) :: Γ) ⊢[PRAAx] neg (entry V i ≐ entry V j) :=
      .orE (Order.lt_or_gt_of_ne hn)
        (Order.ne_symm (distinct_at V N j i h.wk.wk hj.wk.wk Prf.hyp0))
        (distinct_at V N i j h.wk.wk hi.wk.wk Prf.hyp0)
    exact (eqb_of_ne different).eqTrans (eqb_of_ne hn).eqSymm

/-- Select a weighted entry by the queried rank, from the rank and row sequences. -/
private def fiberB : PTm 2 :=
  eqb (fstT (var 1)) (entry (fstT (sndT (var 1))) (var 0)) * entry (sndT (sndT (var 1))) (var 0)

private theorem fiber_at (V P i j : PTm n) :
    Γ ⊢[PRAAx] inst2 fiberB j (pairT i (pairT V P)) ≐ eqb i (entry V j) * entry P j := by
  simp only [inst2, fiberB, PTm.subst_mul, subst_eqb, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pair := snd_pair (Γ := Γ) i (pairT V P)
  have first := (congrFst pair).eqTrans (fst_pair V P)
  have second := (congrSnd pair).eqTrans (snd_pair V P)
  exact congrMul (Common.congrEqb (fst_pair _ _) (entry_congr first (.eqRefl _)))
    (entry_congr second (.eqRefl _))

private def byRankB : PTm 2 := ap2 (sumF fiberB) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

/-- The sequence that computes the selected rows indexed by rank. -/
def byRank (P N : PTm n) : PTm n := sequence byRankB N (pairT N (pairT (rankVector P N) P))

ipra_subst byRank [subst_sequence, subst_pairT, subst_rankVector]

private theorem byRank_at (P V N j : PTm n) :
    Γ ⊢[PRAAx] inst2 byRankB j (pairT N (pairT V P)) ≐
      ap2 (sumF fiberB) N (pairT j (pairT V P)) := by
  simp only [inst2, byRankB, subst_ap2, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 (sumF fiberB) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

private theorem selected_spike_at (P i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB selectedRowB) j (pairT i P) ≐ eqb i j * entry P j := by
  rw [inst2_dB]
  simp only [selectedRowB, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl _)) (entry_congr (snd_pair _ _) (.eqRefl _))

/-- Recover each selected entry by looking up its rank in the computed row list. -/
theorem entry_at_rank (P : PTm n) {N i : PTm n}
    (h : Γ ⊢[PRAAx] distinct P N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (byRank P N) (entry (rankVector P N) i) ≐ entry P i := by
  let V := rankVector P N
  have tv := rank_tuple P N h
  have valid := range_at V N i tv.andE₂.andE₁ hi
  refine (sequence_decode byRankB valid).eqTrans
    ((byRank_at P V N (entry V i)).eqTrans ?_)
  have distinctRank : Γ.map Fm.shift ⊢[PRAAx] distinct (Syn.shift V) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_distinct] using tv.andE₂.andE₂.shift
  have sumEq := sum_congr_bounded fiberB (dB selectedRowB)
      (pairT (entry V i) (pairT V P)) (pairT i P) N (.allI (.impI (by
    simpa only [Syn.shift, subst_pairT, subst_entry] using
      (fiber_at (Syn.shift V) (Syn.shift P) (entry (Syn.shift V) (Syn.shift i)) (var 0)).eqTrans
        ((congrMul (entry_eqb_of_distinct (Syn.shift V) distinctRank.wk (Order.shift_lt hi).wk Prf.hyp0) (.eqRefl _)).eqTrans
          (selected_spike_at (Syn.shift P) (Syn.shift i) (var 0)).eqSymm))))
  exact sumEq.eqTrans ((sum_delta selectedRowB hi).eqTrans (by simp [selectedRowB, inst2]; exact .eqRefl _))

/-- The rank-indexed row list supplies the ranked readback used by the permutation decoder. -/
theorem by_rank_readback (P N : PTm n) (h : Γ ⊢[PRAAx] distinct P N) :
    Γ ⊢[PRAAx] rankedReadback P (byRank P N) N := by
  refine .allI (.impI ?_)
  have hs : Γ.map Fm.shift ⊢[PRAAx] distinct (Syn.shift P) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_distinct] using h.shift
  simpa only [Syn.shift, subst_byRank, subst_rankVector] using
    entry_at_rank (Syn.shift P) hs.wk Prf.hyp0

private def eqRow : PTm 2 := eqb (var 1) (var 0)

private theorem eqRow_at (i j : PTm n) : inst2 eqRow i j = eqb j i := by
  simp [inst2, eqRow, subst_eqb]

private def markB : PTm 2 := eqb (fstT (var 1)) (entry (sndT (var 1)) (var 0))

private theorem mark_at (V j i : PTm n) :
    Γ ⊢[PRAAx] inst2 markB i (pairT j V) ≐ eqb j (entry V i) := by
  simp only [inst2, markB, subst_eqb, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Common.congrEqb (fst_pair _ _) (entry_congr (snd_pair _ _) (.eqRefl _))

private theorem eqRow_total {j N : PTm n} (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] ap2 (sumF eqRow) N j ≐ one := by
  have delta := sum_delta (one : PTm 2) (x := zero) hj
  have e : inst2 (one : PTm 2) j zero = one := by simp [inst2]
  rw [e] at delta
  refine (sum_congr_bounded eqRow (dB (one : PTm 2)) j (pairT j zero) N
    (.allI (.impI ?_))).eqTrans delta
  rw [shift_pairT, eqRow_at, inst2_dB]
  have oneAt : inst2 (one : PTm 2) (var 0 : PTm (n + 1)) (sndT (pairT (Syn.shift j) (Syn.shift zero))) = one :=
    by simp [inst2]
  rw [oneAt]
  exact ((congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl _)) (.eqRefl _)).eqTrans
    (Common.mul_one_right _)).eqSymm

private theorem permutation_hit_count {V j N : PTm n} (h : Γ ⊢[PRAAx] tuple V N)
    (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx] ap2 (sumF markB) N (pairT j V) ≐ one := by
  let w := encode V N
  have valid := (checker_reflection N w).iffMpr (encoded_tuple V N h)
  have total := (permutation_sum eqRow N w j (encode_bound V N h.andE₂.andE₁) valid).eqTrans (eqRow_total hj)
  refine (sum_congr_bounded markB (reader eqRow) (pairT j V) (data N w j) N
    (.allI (.impI ?_))).eqTrans total
  have rangeShift : Γ.map Fm.shift ⊢[PRAAx]
      LeanProofs.IPRA.Foundations.RuntimePermutationWords.range (Syn.shift V) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, LeanProofs.IPRA.Foundations.RuntimePermutationWords.subst_range]
      using h.andE₂.andE₁.shift
  have digitAt := encode_decode (Syn.shift V) (Syn.shift N) (var 0) rangeShift.wk Prf.hyp0
  have readAt := (reader_at eqRow (Syn.shift N) (encode (Syn.shift V) (Syn.shift N)) (Syn.shift j) (var 0)).eqTrans
    (congrInst2 eqRow digitAt (.eqRefl _))
  rw [eqRow_at] at readAt
  simpa only [w, Syn.shift, subst_pairT, subst_data, subst_encode] using
    (mark_at (Syn.shift V) (Syn.shift j) (var 0)).eqTrans readAt.eqSymm

private def rankIndex (V N j : PTm n) : PTm n := wit markB N (pairT j V)

private theorem permutation_hit {V j N : PTm n} (h : Γ ⊢[PRAAx] tuple V N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (rankIndex V N j) N ⋏ (entry V (rankIndex V N j) ≐ j) := by
  let param := pairT j V
  have total := permutation_hit_count h hj
  refine .orE (ex_cases markB N param) ?_ ?_
  · let Δ := (exB markB N param ≐ zero) :: Γ
    have fails : Δ ⊢[PRAAx] exB markB N param ≐ zero := Prf.hyp0
    have vanish : Δ ⊢[PRAAx] ap2 (sumF markB) N param ≐ zero := by
      refine sum_zero_of_bounded markB param N (.allI (.impI ?_))
      have fs : Δ.map Fm.shift ⊢[PRAAx] exB markB (Syn.shift N) (Syn.shift param) ≐ zero := by
        simpa [Fm.shift, Syn.shift, exB, allB] using fails.shift
      exact ex_none markB fs.wk Prf.hyp0
    exact one_ne_zero _ (total.wk.eqSymm.eqTrans vanish)
  · let Δ := (exB markB N param ≐ one) :: Γ
    have on : Δ ⊢[PRAAx] exB markB N param ≐ one := Prf.hyp0
    have hit := ex_elim markB on
    refine .andI hit.andE₁ ?_
    have pending : Δ ⊢[PRAAx] neg (eqb j (entry V (rankIndex V N j)) ≐ zero) :=
      .impI (.impE hit.andE₂.wk ((mark_at V j (rankIndex V N j)).wk.eqTrans Prf.hyp0))
    exact (eq_of_eqb_ne pending).eqSymm

/-- Original position of the row at the given rank. -/
def inverseRank (P N j : PTm n) : PTm n := rankIndex (rankVector P N) N j

ipra_subst inverseRank [rankIndex, subst_rankVector, wit, Search.mu, subst_ap2, subst_pairT]

/-- The computed inverse position of a bounded rank carries that exact rank. -/
theorem inverse_rank_value (P : PTm n) {N j : PTm n}
    (h : Γ ⊢[PRAAx] distinct P N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (inverseRank P N j) N ⋏ (entry (rankVector P N) (inverseRank P N j) ≐ j) :=
  permutation_hit (rank_tuple P N h) hj

/-- Every in-range rank reads its original row at the computed inverse position. -/
theorem inverse_rank_at (P : PTm n) {N j : PTm n}
    (h : Γ ⊢[PRAAx] distinct P N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (inverseRank P N j) N ⋏
      (entry P (inverseRank P N j) ≐ entry (byRank P N) j) := by
  have hit := inverse_rank_value P h hj
  exact .andI hit.andE₁ ((entry_at_rank P h hit.andE₁).eqSymm.eqTrans
    (entry_congr (.eqRefl _) hit.andE₂))

/-- Every entry of the ranked list inherits a common bound on the original entries. -/
theorem by_rank_entry_lt (P : PTm n) {N j B : PTm n}
    (h : Γ ⊢[PRAAx] distinct P N) (hj : Γ ⊢[PRAAx] lt j N)
    (bounds : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (entry (Syn.shift P) (var 0)) (Syn.shift B))) :
    Γ ⊢[PRAAx] lt (entry (byRank P N) j) B := by
  let V := rankVector P N
  let i := rankIndex V N j
  have hit := permutation_hit (rank_tuple P N h) hj
  have read := (entry_congr (.eqRefl (byRank P N)) hit.andE₂.eqSymm).eqTrans
    (entry_at_rank P h hit.andE₁)
  have atI := Prf.allE i bounds
  simp only [Fm.subst_imp, subst_lt, subst_entry, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at atI
  exact lt_congr read.eqSymm (.eqRefl B) (.impE atI hit.andE₁)

/-- Reconstruct the ranked sequence from any source with the same entries at each rank. -/
theorem by_rank_eq_sequence (f : PTm 2) (P N x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (entry (byRank (Syn.shift P) (Syn.shift N)) (var 0) ≐ inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] byRank P N ≐ sequence f N x := by
  unfold byRank
  refine sequence_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  have hi : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have entryAt := sequence_decode byRankB hi (x := pairT (Syn.shift N)
    (pairT (rankVector (Syn.shift P) (Syn.shift N)) (Syn.shift P)))
  simpa only [Syn.shift, subst_pairT, subst_rankVector, byRank] using
    entryAt.eqSymm.eqTrans (.impE h.allOpen.wk hi)

/-- For distinct rows, reading the computed sequence at increasing ranks reads increasing rows. -/
theorem by_rank_strict (P : PTm n) {i j N : PTm n}
    (h : Γ ⊢[PRAAx] distinct P N) (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (entry (byRank P N) i) (entry (byRank P N) j) := by
  let V := rankVector P N
  have tv := rank_tuple P N h
  let u := rankIndex V N i
  let v := rankIndex V N j
  have ui := permutation_hit tv (lt_of_lt_of_le hij (le_of_lt hj))
  have vj := permutation_hit tv hj
  have readI := (entry_congr (.eqRefl _) ui.andE₂.eqSymm).eqTrans (entry_at_rank P h ui.andE₁)
  have readJ := (entry_congr (.eqRefl _) vj.andE₂.eqSymm).eqTrans (entry_at_rank P h vj.andE₁)
  refine lt_congr readI.eqSymm readJ.eqSymm ?_
  refine .orE (lt_or_le (entry P u) (entry P v)) Prf.hyp0 ?_
  refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
  · have rowLt : lt (entry P v) (entry P u) :: le (entry P v) (entry P u) :: Γ ⊢[PRAAx]
        lt (entry P v) (entry P u) := Prf.hyp0
    have r := rank_lt_of_row_lt selectedRowB (N := N) (x := P) (j := u) vj.andE₁.wk.wk
      (by simpa [selectedRowB, inst2] using rowLt)
    have reversed := lt_congr ((rank_vector_at P vj.andE₁).eqSymm.eqTrans vj.andE₂).wk.wk
      ((rank_vector_at P ui.andE₁).eqSymm.eqTrans ui.andE₂).wk.wk
      (by simpa [selectedRowB, inst2] using r)
    exact le_lt_absurd _ (le_of_lt hij.wk.wk) reversed
  · have equal : _ ⊢[PRAAx] entry P v ≐ entry P u :=
      Prf.hyp0 (Γ := le (entry P v) (entry P u) :: Γ)
    have r := congrAp2 (sumF (TerminalRowRanks.belowB selectedRowB)) (.eqRefl N)
      (congrPairT equal (.eqRefl P))
    exact .botE _ (.impE (Common.ne_of_lt hij.wk.wk)
      (((ui.andE₂.eqSymm.eqTrans (rank_vector_at P ui.andE₁)).wk.wk.eqTrans r.eqSymm).eqTrans
        ((rank_vector_at P vj.andE₁).eqSymm.eqTrans vj.andE₂).wk.wk))

/-- The increasing list and its permutation position together determine each original row. -/
theorem ordered_choice_readback (P Q : PTm n) {N i : PTm n}
    (hP : Γ ⊢[PRAAx] distinct P N) (hQ : Γ ⊢[PRAAx] distinct Q N)
    (hRows : Γ ⊢[PRAAx] byRank P N ≐ byRank Q N)
    (hOrder : Γ ⊢[PRAAx] position (rankVector P N) N ≐ position (rankVector Q N) N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] entry P i ≐ entry Q i :=
  (entry_at_rank P hP hi).eqSymm.eqTrans
    ((entry_congr hRows (rank_entry_of_position_eq P Q hP hQ hOrder hi)).eqTrans
      (entry_at_rank Q hQ hi))

/-! ## Row weights are unchanged by ordering -/

private theorem rankIndex_of_entry (V : PTm n) {N i : PTm n}
    (h : Γ ⊢[PRAAx] tuple V N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rankIndex V N (entry V i) ≐ i := by
  have hit := permutation_hit h (range_at V N i h.andE₂.andE₁ hi)
  have faithful := entry_eqb_of_distinct V h.andE₂.andE₂ hit.andE₁ hi
  exact Common.eq_of_eqb (faithful.eqSymm.eqTrans (eqb_of_eq hit.andE₂))

private def orderParameter (V N Q x : PTm n) : PTm n :=
  pairT (pairT V N) (pairT Q x)

private def forwardB : PTm 2 := entry (fstT (fstT (var 1))) (var 0)

private def inverseB : PTm 2 := rankIndex (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)

private theorem forward_at (V N Q x j : PTm n) :
    Γ ⊢[PRAAx] inst2 forwardB j (orderParameter V N Q x) ≐ entry V j := by
  simp only [inst2, forwardB, subst_entry, subst_fstT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr ((congrFst (fst_pair _ _)).eqTrans (fst_pair V N)) (.eqRefl _)

private theorem inverse_at (V N Q x j : PTm n) :
    Γ ⊢[PRAAx] inst2 inverseB j (orderParameter V N Q x) ≐ rankIndex V N j := by
  simp only [inst2, inverseB, rankIndex, wit, Search.mu, subst_ap2, subst_pairT, subst_sndT,
    subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 _ ((congrSnd (fst_pair _ _)).eqTrans (snd_pair V N))
    (congrPairT (.eqRefl _) ((congrFst (fst_pair _ _)).eqTrans (fst_pair V N)))

private def rowWeightB (w : PTm 2) : PTm 2 :=
  inst2 w (entry (fstT (var 1)) (var 0)) (sndT (var 1))

/-- Multiply the weights of the first `N` selected rows. -/
def rowProduct (w : PTm 2) (P N x : PTm n) : PTm n :=
  ap2 (prodF (rowWeightB w)) N (pairT P x)

ipra_subst rowProduct [subst_ap2, subst_pairT]

private theorem row_weight_at (w : PTm 2) (P x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowWeightB w) j (pairT P x) ≐ inst2 w (entry P j) x := by
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT P x] (rowWeightB w) ≐ _
  simp only [rowWeightB, subst_inst2, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 w (entry_congr (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

theorem row_product_zero (w : PTm 2) (P x : PTm n) : Γ ⊢[PRAAx] rowProduct w P zero x ≐ one :=
  prod_zero (rowWeightB w) (pairT P x)

theorem row_product_succ (w : PTm 2) (P N x : PTm n) :
    Γ ⊢[PRAAx] rowProduct w P (succ N) x ≐ rowProduct w P N x * inst2 w (entry P N) x :=
  (prod_succ (rowWeightB w) N (pairT P x)).eqTrans
    (congrMul (.eqRefl _) (row_weight_at w P x N))

/-- Split off the first row when the remaining rows agree with another sequence. -/
theorem row_product_cons (w : PTm 2) (P Q N x r : PTm n)
    (head : Γ ⊢[PRAAx] entry P zero ≐ r)
    (tail : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (entry (Syn.shift P) (succ (var 0)) ≐ entry (Syn.shift Q) (var 0)))) :
    Γ ⊢[PRAAx] rowProduct w P (succ N) x ≐ inst2 w r x * rowProduct w Q N x := by
  let f := rowWeightB w
  let arg := pairT P x
  have front : Γ ⊢[PRAAx] ap2 (prodF f) one arg ≐ inst2 w r x := by
    refine (prod_succ f zero arg).eqTrans ?_
    exact (congrMul (prod_zero f arg) ((row_weight_at w P x zero).eqTrans
      (congrInst2 w head (.eqRefl _)))).eqTrans (one_mul _)
  have rest : Γ ⊢[PRAAx] ap2 (prodF (offB f)) N (pairT one arg) ≐ rowProduct w Q N x := by
    unfold rowProduct
    refine prod_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [arg, shift_pairT, inst2_offB]
    rw [show Syn.shift (one : PTm n) = one by simp [Syn.shift]]
    have atSucc : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx]
        fstT (pairT one (pairT (Syn.shift P) (Syn.shift x))) + var 0 ≐ succ (var 0) :=
      (congrAdd (fst_pair _ _) (.eqRefl _)).eqTrans
        ((add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)
    exact (congrInst2 f atSucc (snd_pair _ _)).eqTrans
      ((row_weight_at w (Syn.shift P) (Syn.shift x) (succ (var 0))).eqTrans
        ((congrInst2 w (.impE tail.allOpen.wk Prf.hyp0) (.eqRefl _)).eqTrans
          (row_weight_at w (Syn.shift Q) (Syn.shift x) (var 0)).eqSymm))
  have splitAtOne := (succ_eq_add_one (Γ := Γ) N).eqTrans (add_comm _ _)
  exact (congrAp2 (prodF f) splitAtOne (.eqRefl arg)).eqTrans
    ((Foundations.MixedRadix.prod_split f one N arg).eqTrans (congrMul front rest))

private def liftedWeightB (w : PTm 2) : PTm 2 := inst2 (rowWeightB w) (var 0) (sndT (var 1))

private theorem lifted_weight_at (w : PTm 2) (V N Q x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftedWeightB w) j (orderParameter V N Q x) ≐ inst2 w (entry Q j) x := by
  change Γ ⊢[PRAAx] Syn.subst ![j, orderParameter V N Q x] (liftedWeightB w) ≐ _
  simp only [liftedWeightB, subst_inst2, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (congrInst2 (rowWeightB w) (.eqRefl j) (snd_pair _ _)).eqTrans (row_weight_at w Q x j)

/-- Sorting a choice of distinct rows preserves the product of any natural row weights. -/
theorem row_product_by_rank (w : PTm 2) (P N x : PTm n) (h : Γ ⊢[PRAAx] distinct P N) :
    Γ ⊢[PRAAx] rowProduct w P N x ≐ rowProduct w (byRank P N) N x := by
  let V := rankVector P N
  let Q := byRank P N
  let arg := orderParameter V N Q x
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have short : Γ.map Fm.shift ⊢[PRAAx] tuple (Syn.shift V) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_tuple] using (rank_tuple P N h).shift
  have rankRange : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 forwardB (var 0) (Syn.shift arg)) (Syn.shift N)) := by
    refine .allI (.impI ?_)
    have rankBound := range_at (Syn.shift V) (Syn.shift N) (var 0) short.andE₂.andE₁.wk Prf.hyp0
    simpa only [Δ, arg, orderParameter, Syn.shift, subst_pairT] using
      lt_congr (forward_at (Syn.shift V) (Syn.shift N) (Syn.shift Q) (Syn.shift x) (var 0)).eqSymm
        (.eqRefl _) rankBound
  have inverse : Γ ⊢[PRAAx] Permutation.invAll forwardB inverseB N arg := by
    refine .allI (.impI ?_)
    have hj : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift N) :=
      Prf.hyp0
    have hit := permutation_hit short.wk hj
    have lookup := inverse_at (Γ := Δ) (Syn.shift V) (Syn.shift N) (Syn.shift Q) (Syn.shift x) (var 0)
    have decoded := (congrInst2 forwardB lookup (.eqRefl _)).eqTrans
      ((forward_at (Syn.shift V) (Syn.shift N) (Syn.shift Q) (Syn.shift x) _).eqTrans hit.andE₂)
    simpa only [Δ, arg, orderParameter, Syn.shift, subst_pairT] using
      Prf.andI (lt_congr lookup.eqSymm (.eqRefl _) hit.andE₁) decoded
  have returns : Γ ⊢[PRAAx] Permutation.retAll forwardB inverseB N arg := by
    refine .allI (.impI ?_)
    have lookup := forward_at (Γ := Δ) (Syn.shift V) (Syn.shift N) (Syn.shift Q) (Syn.shift x) (var 0)
    have decoded := (congrInst2 inverseB lookup (.eqRefl _)).eqTrans
      ((inverse_at (Syn.shift V) (Syn.shift N) (Syn.shift Q) (Syn.shift x) _).eqTrans
        (rankIndex_of_entry (Syn.shift V) short.wk Prf.hyp0))
    simpa only [Δ, arg, orderParameter, Syn.shift, subst_pairT] using decoded
  have sorted : Γ ⊢[PRAAx] ap2 (prodF (liftedWeightB w)) N arg ≐ rowProduct w Q N x := by
    refine prod_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simpa only [Δ, arg, orderParameter, Syn.shift, subst_pairT] using
      (lifted_weight_at w (Syn.shift V) (Syn.shift N) (Syn.shift Q) (Syn.shift x) (var 0)).eqTrans
        (row_weight_at w (Syn.shift Q) (Syn.shift x) (var 0)).eqSymm
  have original : Γ ⊢[PRAAx] ap2 (prodF (Permutation.FS (liftedWeightB w) forwardB)) N arg ≐
      rowProduct w P N x := by
    refine prod_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [Permutation.inst2_FS]
    have hs : Γ.map Fm.shift ⊢[PRAAx] distinct (Syn.shift P) (Syn.shift N) := by
      simpa only [Fm.shift, Syn.shift, subst_distinct] using h.shift
    let shiftedArg := orderParameter (Syn.shift V) (Syn.shift N) (Syn.shift Q) (Syn.shift x)
    have first := congrInst2 (liftedWeightB w)
      (forward_at (Γ := Δ) (Syn.shift V) (Syn.shift N) (Syn.shift Q) (Syn.shift x) (var 0)) (.eqRefl shiftedArg)
    have second := lifted_weight_at (Γ := Δ) w (Syn.shift V) (Syn.shift N) (Syn.shift Q) (Syn.shift x)
      (entry (Syn.shift V) (var 0))
    have readback : Δ ⊢[PRAAx] entry (Syn.shift Q) (entry (Syn.shift V) (var 0)) ≐
        entry (Syn.shift P) (var 0) := by
      simpa only [V, Q, Syn.shift, subst_rankVector, subst_byRank] using
        entry_at_rank (Γ := Δ) (i := var 0) (Syn.shift P) hs.wk Prf.hyp0
    simpa only [Δ, arg, V, Q, shiftedArg, orderParameter, Syn.shift, subst_pairT, subst_entry, subst_rankVector, subst_byRank] using
      first.eqTrans (second.eqTrans ((congrInst2 w readback (.eqRefl _)).eqTrans
        (row_weight_at w (Syn.shift P) (Syn.shift x) (var 0)).eqSymm))
  exact original.eqSymm.eqTrans ((Permutation.prod_perm_bounded rankRange inverse returns).eqTrans sorted)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowOrdering
