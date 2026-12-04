import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.PolyRing
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowOrdering
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.WordDigits
import IPRADerivations.Foundations.InjectionCount

/-!
# Multiplicity of terminal row choices

Words of length `N` in base `b` encode ordered choices of `N` terminal row
indices. Among choices with distinct rows and a common increasing row list,
the position of the rank permutation uniquely identifies the entire word.
The fixed row list therefore has at most `N!` active encodings. Their
total product weight is bounded by the weight of that list times `N!`.
The selection data contains the word base followed by the length and
any further data used by the mask or the row weights.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct subst_distinct position subst_position)
open TerminalRowRanks (rankVector subst_rankVector rank_position_lt_factorial)
open TerminalRowOrdering (byRank subst_byRank by_rank_entry_lt by_rank_eq_sequence by_rank_strict
  ordered_choice_readback)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code code_lt dg_lt ev_curry_of_lt)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def digitB : PTm 2 := coef (fstT (var 1)) (sndT (var 1)) (var 0)

/-- The rows of a base-`b` word, read from least significant digit to most significant. -/
def digitRows (b N a : PTm n) : PTm n := sequence digitB N (pairT b a)

ipra_subst digitRows [subst_sequence, subst_pairT]

private theorem digit_body_at (b a i : PTm n) :
    Γ ⊢[PRAAx] inst2 digitB i (pairT b a) ≐ coef b a i := by
  show Γ ⊢[PRAAx] Syn.subst ![i, pairT b a] digitB ≐ _
  simp only [digitB, coef, rem, quo, pw, subst_ap2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact coef_congr (fst_pair _ _) (snd_pair _ _) (.eqRefl _)

/-- Reading the decoded sequence returns the corresponding digit of the word. -/
theorem digit_rows_at (b a : PTm n) {i N : PTm n} (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (digitRows b N a) i ≐ coef b a i :=
  (sequence_decode digitB hi).eqTrans (digit_body_at b a i)

/-- Within a fixed increasing row list, the rank ordinal determines the encoded word. -/
theorem encoded_choice_order_injective {b N a d : PTm n}
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt a (pw b N)) (hd : Γ ⊢[PRAAx] lt d (pw b N))
    (da : Γ ⊢[PRAAx] distinct (digitRows b N a) N)
    (dd : Γ ⊢[PRAAx] distinct (digitRows b N d) N)
    (rows : Γ ⊢[PRAAx] byRank (digitRows b N a) N ≐ byRank (digitRows b N d) N)
    (order : Γ ⊢[PRAAx] position (rankVector (digitRows b N a) N) N ≐
      position (rankVector (digitRows b N d) N) N) : Γ ⊢[PRAAx] a ≐ d := by
  refine word_ext hb ha hd ?_
  have da' : Γ.map Fm.shift ⊢[PRAAx] distinct (digitRows (Syn.shift b) (Syn.shift N) (Syn.shift a))
      (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_distinct, subst_digitRows] using da.shift
  have dd' : Γ.map Fm.shift ⊢[PRAAx] distinct (digitRows (Syn.shift b) (Syn.shift N) (Syn.shift d))
      (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_distinct, subst_digitRows] using dd.shift
  have rows' : Γ.map Fm.shift ⊢[PRAAx]
      byRank (digitRows (Syn.shift b) (Syn.shift N) (Syn.shift a)) (Syn.shift N) ≐
      byRank (digitRows (Syn.shift b) (Syn.shift N) (Syn.shift d)) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, Fm.subst_eq, subst_byRank, subst_digitRows] using rows.shift
  have order' : Γ.map Fm.shift ⊢[PRAAx]
      position (rankVector (digitRows (Syn.shift b) (Syn.shift N) (Syn.shift a)) (Syn.shift N)) (Syn.shift N) ≐
      position (rankVector (digitRows (Syn.shift b) (Syn.shift N) (Syn.shift d)) (Syn.shift N)) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, Fm.subst_eq, subst_position, subst_rankVector, subst_digitRows] using order.shift
  have hi : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have atIndex := ordered_choice_readback _ _ da'.wk dd'.wk rows'.wk order'.wk hi
  exact (digit_rows_at _ _ hi).eqSymm.eqTrans (atIndex.eqTrans (digit_rows_at _ _ hi))

private def rowB : PTm 2 := entry (var 1) (var 0)

private theorem row_at (P i : PTm n) : inst2 rowB i P = entry P i := by
  simp [inst2, rowB]

/-- Pack the increasing rank-indexed list in the same base and length as the input word. -/
def rankedWord (b N a : PTm n) : PTm n := code rowB N b (byRank (digitRows b N a) N)

ipra_subst rankedWord [subst_ap2, subst_pairT, subst_byRank, subst_digitRows]

/-- The rank word lies within the original word bound, even for length zero. -/
theorem ranked_word_bound {b : PTm n} (N a : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] lt (rankedWord b N a) (pw b N) :=
  code_lt rowB (Common.pos_of_one_le hb) N _

/-- The digits of the rank word are the original selected rows in increasing order. -/
theorem ranked_word_digit {b N a i : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] distinct (digitRows b N a) N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] coef b (rankedWord b N a) i ≐ entry (byRank (digitRows b N a) N) i := by
  have range : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (entry (Syn.shift (digitRows b N a)) (var 0)) (Syn.shift b)) := by
    refine .allI (.impI ?_)
    have hb' := Common.pos_of_one_le (Order.shift_one_le hb)
    have hi' : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
    simpa only [Syn.shift, subst_digitRows] using
      lt_congr (digit_rows_at (Syn.shift b) (Syn.shift a) hi').eqSymm (.eqRefl _)
        (dg_lt hb'.wk (var 0) (Syn.shift a))
  have bound := by_rank_entry_lt (digitRows b N a) hd hi range
  have hdigit : Γ ⊢[PRAAx] lt (inst2 rowB i (byRank (digitRows b N a) N)) b := by
    rwa [row_at]
  simpa only [rankedWord, row_at] using ev_curry_of_lt rowB (Common.pos_of_one_le hb) hi hdigit

/-- Decoding the bounded rank word gives the very same sequence code as rank ordering. -/
theorem ranked_word_rows {b N a : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] distinct (digitRows b N a) N) :
    Γ ⊢[PRAAx] digitRows b N (rankedWord b N a) ≐ byRank (digitRows b N a) N := by
  refine (by_rank_eq_sequence digitB (digitRows b N a) N (pairT b (rankedWord b N a))
    (.allI (.impI ?_))).eqSymm
  have hd' : Γ.map Fm.shift ⊢[PRAAx] distinct (digitRows (Syn.shift b) (Syn.shift N) (Syn.shift a))
      (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_distinct, subst_digitRows] using hd.shift
  have hi : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  simpa only [Syn.shift, subst_pairT, subst_rankedWord, subst_digitRows] using
    (ranked_word_digit (Order.shift_one_le hb).wk hd'.wk hi).eqSymm.eqTrans
      (digit_body_at (Syn.shift b) (rankedWord (Syn.shift b) (Syn.shift N) (Syn.shift a)) (var 0)).eqSymm

/-- The decoded rank word is strictly increasing through the selected length. -/
theorem ranked_word_strict {b N a i j : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] distinct (digitRows b N a) N)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (entry (digitRows b N (rankedWord b N a)) i)
      (entry (digitRows b N (rankedWord b N a)) j) := by
  have same := ranked_word_rows hb hd
  exact lt_congr (entry_congr same (.eqRefl _)).eqSymm (entry_congr same (.eqRefl _)).eqSymm
    (by_rank_strict _ hd hij hj)

open LeanProofs.IPRA.Foundations.InjectionCount
  (coll viol clB rowCB vB inst2_clB inst2_rowCB inst2_vB injection_count)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open LeanProofs.IPRA.Signum (sg sg_zero)

/-- Word base stored in the selection data. -/
abbrev rowBase (y : PTm n) : PTm n := fstT y

/-- Word length stored in the selection data. -/
abbrev rowLength (y : PTm n) : PTm n := fstT (sndT y)

/-- Decode a selection word using the base and length in the selection data. -/
abbrev choiceRows (y a : PTm n) : PTm n := digitRows (rowBase y) (rowLength y) a

/-- Exclusive bound on selection words. -/
abbrev choiceBound (y : PTm n) : PTm n := pw (rowBase y) (rowLength y)
private abbrev orderAt (y a : PTm n) : PTm n :=
  position (rankVector (choiceRows y a) (rowLength y)) (rowLength y)

private def orderB : PTm 2 := orderAt (var 1) (var 0)

private theorem order_at (y a : PTm n) : inst2 orderB a y = orderAt y a := by
  simp [inst2, orderB, subst_position, subst_rankVector, subst_digitRows, subst_fstT, subst_sndT]

/-- Active words have distinct rows and read back the same increasing list. -/
def compatible (c : PTm 2) (y Q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (choiceBound (Syn.shift y)) ⟶
    ((inst2 c (var 0) (Syn.shift y) ≐ zero) ⟶ .bot) ⟶
      distinct (choiceRows (Syn.shift y) (var 0)) (rowLength (Syn.shift y)) ⋏
      (byRank (choiceRows (Syn.shift y) (var 0)) (rowLength (Syn.shift y)) ≐ Syn.shift Q))

ipra_subst compatible [subst_distinct, subst_digitRows, subst_byRank, subst_fstT, subst_sndT,
  subst_ap2, subst_inst2, Syn.subst_shift, Syn.shift_subst]

private theorem compatible_at (c : PTm 2) {y Q a : PTm n}
    (h : Γ ⊢[PRAAx] compatible c y Q) (ha : Γ ⊢[PRAAx] lt a (choiceBound y))
    (hc : Γ ⊢[PRAAx] neg (inst2 c a y ≐ zero)) :
    Γ ⊢[PRAAx] distinct (choiceRows y a) (rowLength y) ⋏
      (byRank (choiceRows y a) (rowLength y) ≐ Q) := by
  have all := Prf.allE a (show Γ ⊢[PRAAx] Fm.all _ from h)
  simp only [Fm.subst_imp, Fm.subst_bot, Fm.subst_and, Fm.subst_eq, subst_lt,
    subst_ap2, subst_inst2, subst_fstT, subst_sndT, subst_distinct, subst_digitRows, subst_byRank,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at all
  exact .impE (.impE all ha) hc

private theorem shift_compatible (c : PTm 2) {y Q : PTm n} (h : Γ ⊢[PRAAx] compatible c y Q) :
    Γ.map Fm.shift ⊢[PRAAx] compatible c (Syn.shift y) (Syn.shift Q) := by
  simpa only [Fm.shift, Syn.shift, subst_compatible] using h.shift

private theorem shift_choice_bound {y i : PTm n} (h : Γ ⊢[PRAAx] lt i (choiceBound y)) :
    Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift i) (choiceBound (Syn.shift y)) := by
  simpa only [Fm.shift, Syn.shift, subst_lt, pw, subst_ap2, subst_fstT, subst_sndT] using h.shift

private theorem collision_at (c : PTm 2) {y Q i j : PTm n}
    (h : Γ ⊢[PRAAx] compatible c y Q) (hb : Γ ⊢[PRAAx] le one (rowBase y))
    (hi : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (choiceBound y)) :
    Γ ⊢[PRAAx] inst2 (clB c orderB) i (pairT j y) ≐ zero := by
  let ci := inst2 c i y
  let cj := inst2 c j y
  rw [inst2_clB]
  refine (congrMul (congrMul
    (Common.congrSg (congrInst2 c (.eqRefl _) (snd_pair _ _)))
    (Common.congrSg (congrInst2 c (fst_pair _ _) (snd_pair _ _))))
    (Common.congrEqb (congrInst2 orderB (.eqRefl _) (snd_pair _ _))
      (congrInst2 orderB (fst_pair _ _) (snd_pair _ _)))).eqTrans ?_
  rw [order_at, order_at]
  change Γ ⊢[PRAAx] sg ci * sg cj * eqb (orderAt y i) (orderAt y j) ≐ zero
  refine .orE (eq_or_ne ci zero) ?_ ?_
  · exact mul_eq_zero_of_left (mul_eq_zero_of_left
      ((Common.congrSg Prf.hyp0).eqTrans sg_zero))
  refine .orE (eq_or_ne cj zero) ?_ ?_
  · exact mul_eq_zero_of_left (mul_eq_zero_of_right
      ((Common.congrSg Prf.hyp0).eqTrans sg_zero))
  let Δ := neg (cj ≐ zero) :: neg (ci ≐ zero) :: Γ
  have hj' : Δ ⊢[PRAAx] lt j (choiceBound y) := hj.wk.wk
  have hi' : Δ ⊢[PRAAx] lt i (choiceBound y) := lt_of_lt_of_le hi.wk.wk (le_of_lt hj')
  have ri := compatible_at c (Γ := Δ) h.wk.wk hi' Prf.hyp1
  have rj := compatible_at c (Γ := Δ) h.wk.wk hj' Prf.hyp0
  have unequal : Δ ⊢[PRAAx] neg (orderAt y i ≐ orderAt y j) := .impI
    (.impE (Common.ne_of_lt hi.wk.wk.wk)
      (encoded_choice_order_injective hb.wk.wk.wk hi'.wk hj'.wk
        ri.andE₁.wk rj.andE₁.wk (ri.andE₂.eqTrans rj.andE₂.eqSymm).wk Prf.hyp0))
  exact mul_eq_zero_of_right (eqb_of_ne unequal)

private theorem collision_row (c : PTm 2) {y Q j : PTm n}
    (h : Γ ⊢[PRAAx] compatible c y Q) (hb : Γ ⊢[PRAAx] le one (rowBase y))
    (hj : Γ ⊢[PRAAx] lt j (choiceBound y)) :
    Γ ⊢[PRAAx] inst2 (rowCB c orderB) j y ≐ zero := by
  rw [inst2_rowCB]
  refine sum_zero_of_bounded (clB c orderB) (pairT j y) j (.allI (.impI ?_))
  rw [shift_pairT]
  have base' : Γ.map Fm.shift ⊢[PRAAx] le one (rowBase (Syn.shift y)) := by
    simpa only [Syn.shift, subst_fstT] using (Order.shift_one_le hb)
  exact collision_at c (shift_compatible c h).wk base'.wk Prf.hyp0 (shift_choice_bound hj).wk

private theorem range_at (c : PTm 2) {y Q a : PTm n}
    (h : Γ ⊢[PRAAx] compatible c y Q) (ha : Γ ⊢[PRAAx] lt a (choiceBound y)) :
    Γ ⊢[PRAAx] inst2 (vB c orderB) a (pairT (factorial (rowLength y)) y) ≐ zero := by
  let ca := inst2 c a y
  rw [inst2_vB]
  refine (congrMul (Common.congrSg (congrInst2 c (.eqRefl _) (snd_pair _ _)))
    (congrMonus (.eqRefl _) (congrMonus (fst_pair _ _)
      (congrInst2 orderB (.eqRefl _) (snd_pair _ _))))).eqTrans ?_
  rw [order_at]
  change Γ ⊢[PRAAx] sg ca * monus one (monus (factorial (rowLength y)) (orderAt y a)) ≐ zero
  refine .orE (eq_or_ne ca zero) ?_ ?_
  · exact mul_eq_zero_of_left ((Common.congrSg Prf.hyp0).eqTrans sg_zero)
  have rows := (compatible_at c h.wk ha.wk Prf.hyp0).andE₁
  have bound := (rank_position_lt_factorial _ _ rows).andE₁
  exact mul_eq_zero_of_right (Common.one_le_monus_of_lt _ _ bound)

/-- A family of active words with the same sorted distinct rows has at most `N!` members. -/
theorem ordered_choice_count_le (c : PTm 2) {y Q : PTm n}
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (h : Γ ⊢[PRAAx] compatible c y Q) :
    Γ ⊢[PRAAx] le (ap2 (sumF (Foundations.InjectionCount.sgB c)) (choiceBound y) y) (factorial (rowLength y)) := by
  have boundShift : Syn.shift (choiceBound y) = choiceBound (Syn.shift y) := by
    simp only [Syn.shift, subst_ap2, subst_fstT, subst_sndT]
  have base' : Γ.map Fm.shift ⊢[PRAAx] le one (rowBase (Syn.shift y)) := by
    simpa only [Syn.shift, subst_fstT] using (Order.shift_one_le hb)
  have noCollision : Γ ⊢[PRAAx] coll c orderB (choiceBound y) y ≐ zero := by
    refine sum_zero_of_bounded (rowCB c orderB) y (choiceBound y) (.allI ?_)
    rw [boundShift]
    exact .impI (collision_row c (shift_compatible c h).wk base'.wk Prf.hyp0)
  have noEscape : Γ ⊢[PRAAx] viol c orderB (choiceBound y) (factorial (rowLength y)) y ≐ zero := by
    refine sum_zero_of_bounded (vB c orderB) (pairT (factorial (rowLength y)) y)
      (choiceBound y) (.allI ?_)
    have facShift : Syn.shift (factorial (rowLength y)) = factorial (rowLength (Syn.shift y)) := by
      simp only [Syn.shift, LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound.subst_factorial,
        subst_fstT, subst_sndT]
    rw [shift_pairT, boundShift, facShift]
    exact .impI (range_at c (shift_compatible c h).wk Prf.hyp0)
  exact injection_count c orderB noCollision noEscape

open TerminalRowOrdering (rowProduct row_product_by_rank)

/-- The product of row weights for an active word, and zero for an inactive word. -/
def maskedRowWeightB (c w : PTm 2) : PTm 2 :=
  rowProduct w (choiceRows (var 1) (var 0)) (rowLength (var 1)) (sndT (sndT (var 1))) *
    sg (inst2 c (var 0) (var 1))

/-- Read the masked product at a particular ordered choice. -/
theorem masked_row_weight_at (c w : PTm 2) (y a : PTm n) :
    inst2 (maskedRowWeightB c w) a y =
      rowProduct w (choiceRows y a) (rowLength y) (sndT (sndT y)) * sg (inst2 c a y) := by
  change Syn.subst ![a, y] (maskedRowWeightB c w) = _
  simp only [maskedRowWeightB, rowProduct, PTm.subst_mul, subst_ap2, subst_inst2,
    subst_pairT, subst_digitRows, subst_sndT, subst_fstT, Signum.sg, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The weighted sum over one increasing row list is its weight times its multiplicity. -/
theorem ordered_row_weight_eq (c w : PTm 2) {y Q : PTm n} (h : Γ ⊢[PRAAx] compatible c y Q) :
    Γ ⊢[PRAAx] ap2 (sumF (maskedRowWeightB c w)) (choiceBound y) y ≐
      rowProduct w Q (rowLength y) (sndT (sndT y)) *
        ap2 (sumF (Foundations.InjectionCount.sgB c)) (choiceBound y) y := by
  refine sum_scale_bounded _ _ _ _ _ _ (.allI (.impI ?_))
  rw [masked_row_weight_at, Foundations.InjectionCount.inst2_sgB]
  let y' := Syn.shift y
  let Q' := Syn.shift Q
  let i : PTm (n + 1) := var 0
  let F := inst2 c i y'
  let R := rowProduct w (choiceRows y' i) (rowLength y') (sndT (sndT y'))
  let W := rowProduct w Q' (rowLength y') (sndT (sndT y'))
  let Δ := lt i (choiceBound y') :: Γ.map Fm.shift
  have horizonShift : Syn.shift (choiceBound y) = choiceBound y' := by
    simp only [y', Syn.shift, subst_ap2, subst_fstT, subst_sndT]
  have weightShift : Syn.shift (rowProduct w Q (rowLength y) (sndT (sndT y))) = W := by
    simp only [W, Q', y', rowProduct, Syn.shift, subst_ap2, subst_pairT, subst_fstT, subst_sndT]
  rw [horizonShift, weightShift]
  change Δ ⊢[PRAAx] R * sg F ≐ W * sg F
  refine .orE (eq_or_ne F zero) ?_ ?_
  · have off : ((F ≐ zero) :: Δ) ⊢[PRAAx] sg F ≐ zero :=
      (Common.congrSg Prf.hyp0).eqTrans sg_zero
    exact (mul_eq_zero_of_right off).eqTrans (mul_eq_zero_of_right off).eqSymm
  have valid := compatible_at c (Γ := neg (F ≐ zero) :: Δ)
    (shift_compatible c h).wk.wk Prf.hyp1 Prf.hyp0
  have sorted := row_product_by_rank w (choiceRows y' i) (rowLength y') (sndT (sndT y')) valid.andE₁
  have same : neg (F ≐ zero) :: Δ ⊢[PRAAx]
      rowProduct w (byRank (choiceRows y' i) (rowLength y')) (rowLength y') (sndT (sndT y')) ≐ W :=
    congrAp2 _ (.eqRefl _) (congrPairT valid.andE₂ (.eqRefl _))
  exact congrMul (sorted.eqTrans same) (.eqRefl _)

/-- The weight of a fiber of the row-ordering map is at most its sorted weight times `N!`. -/
theorem ordered_row_weight_le (c w : PTm 2) {y Q : PTm n}
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (h : Γ ⊢[PRAAx] compatible c y Q) :
    Γ ⊢[PRAAx] le (ap2 (sumF (maskedRowWeightB c w)) (choiceBound y) y)
      (rowProduct w Q (rowLength y) (sndT (sndT y)) * factorial (rowLength y)) :=
  le_congr (ordered_row_weight_eq c w h).eqSymm (.eqRefl _)
    (mul_le_mul_left (rowProduct w Q (rowLength y) (sndT (sndT y))) (ordered_choice_count_le c hb h))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity
