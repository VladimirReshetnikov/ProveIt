import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMultiplicity

/-!
# Group terminal row weights by their increasing representatives

Each ordered word contributes its actual masked row-product weight in the
column indexed by its rank word. The row sum preserves that original weight,
and transposing the bounded sum groups the contributions by increasing word.
Every nonempty fiber has weight at most the representative's weight times
the factorial of the row length. The outer sum retains precisely the rank
words with an active ordered preimage.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGrouping

open_ipra exports
open TerminalRowMultiplicity (rankedWord subst_rankedWord ranked_word_bound rowBase rowLength
  choiceRows choiceBound maskedRowWeightB masked_row_weight_at compatible ordered_choice_count_le
  ranked_word_rows)
open LeanProofs.IPRA.Foundations.InjectionCount (delta_one)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct subst_distinct)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial subst_factorial)
open LeanProofs.IPRA.Foundations.BoundedReflection (eqb_cases exB ex_cases ex_none ex_elim wit)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (eq_of_eqb_ne)
open LeanProofs.IPRA.Signum (sg sg_zero)
open TerminalRowOrdering (byRank subst_byRank by_rank_strict rowProduct row_product_by_rank)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev key (y i : PTm n) : PTm n := rankedWord (rowBase y) (rowLength y) i

private def splitB (c w : PTm 2) : PTm 3 :=
  inst2 (maskedRowWeightB c w) (var 0) (var 2) * eqb (key (var 2) (var 0)) (var 1)

private theorem split_at (c w : PTm 2) (y i j : PTm n) :
    inst3 (splitB c w) i j y = inst2 (maskedRowWeightB c w) i y * eqb (key y i) j := by
  simp only [inst3, splitB, PTm.subst_mul, subst_inst2, subst_eqb, subst_rankedWord,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- The grouped column weight body, with input data `⟨bound, y⟩`. -/
abbrev groupedWeightB (c w : PTm 2) : PTm 2 := pB (splitB c w)

/-- The ordered mass in the column for the given bounded rank word. -/
def groupedWeight (c w : PTm 2) (y j : PTm n) : PTm n :=
  ap2 (sumF (colB (splitB c w))) (choiceBound y) (pairT j y)

private theorem split_row (c w : PTm 2) (y i : PTm n) (hb : Γ ⊢[PRAAx] le one (rowBase y)) :
    Γ ⊢[PRAAx] inst2 (oB (splitB c w)) i (pairT (choiceBound y) y) ≐
      inst2 (maskedRowWeightB c w) i y := by
  let G := key y i
  let W := inst2 (maskedRowWeightB c w) i y
  let eqB : PTm 2 := eqb (var 1) (var 0)
  refine (oB_at _ _ _ _).eqTrans ?_
  have scale : Γ ⊢[PRAAx] ap2 (sumF (rowB (splitB c w))) (choiceBound y) (pairT i y) ≐
      W * ap2 (sumF eqB) (choiceBound y) G := by
    refine sum_scale_bounded _ _ _ _ _ _ (.allI (.impI ?_))
    rw [inst2_rowB, shift_pairT]
    have weightShift : Syn.shift W =
        inst2 (maskedRowWeightB c w) (Syn.shift i) (Syn.shift y) := by
      simp only [W, Syn.shift, subst_inst2]
    have eqAt : inst2 eqB (var 0 : PTm (n + 1)) (Syn.shift G) =
        eqb (key (Syn.shift y) (Syn.shift i)) (var 0) := by
      simp [G, eqB, inst2, Syn.shift, subst_rankedWord, subst_fstT, subst_sndT]
    rw [weightShift, eqAt]
    exact (congrInst3 (splitB c w) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      (by rw [split_at]; exact .eqRefl _)
  exact scale.eqTrans ((congrMul (.eqRefl _) (delta_one (ranked_word_bound _ _ hb))).eqTrans
    (Common.mul_one_right W))

/-- Transpose the finite sum to group every ordered word under its single rank word. -/
theorem grouped_weight_total (c w : PTm 2) (y : PTm n) (hb : Γ ⊢[PRAAx] le one (rowBase y)) :
    Γ ⊢[PRAAx] ap2 (sumF (maskedRowWeightB c w)) (choiceBound y) y ≐
      ap2 (sumF (groupedWeightB c w)) (choiceBound y) (pairT (choiceBound y) y) := by
  refine (sum_congr_bounded (maskedRowWeightB c w) (oB (splitB c w)) y
    (pairT (choiceBound y) y) (choiceBound y) (.allI (.impI ?_))).eqTrans
      (fubini (splitB c w) (choiceBound y) (choiceBound y) y)
  have base' : Γ.map Fm.shift ⊢[PRAAx] le one (rowBase (Syn.shift y)) := by
    simpa only [Syn.shift, subst_fstT] using Order.shift_one_le hb
  simpa only [Syn.shift, subst_pairT, subst_ap2, subst_fstT, subst_sndT] using
    (split_row c w (Syn.shift y) (var 0) base'.wk).eqSymm


private def sliceData (y j : PTm n) : PTm n :=
  pairT (rowBase y) (pairT (rowLength y) (pairT y j))

private def sliceBody (c : PTm 2) : PTm 2 :=
  let p := sndT (sndT (var 1))
  inst2 c (var 0) (fstT p) * eqb (key (fstT p) (var 0)) (sndT p)

private theorem slice_base (y j : PTm n) :
    Γ ⊢[PRAAx] rowBase (sliceData y j) ≐ rowBase y :=
  fst_pair _ _

private theorem slice_length (y j : PTm n) :
    Γ ⊢[PRAAx] rowLength (sliceData y j) ≐ rowLength y :=
  (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)

private theorem slice_bound (y j : PTm n) :
    Γ ⊢[PRAAx] choiceBound (sliceData y j) ≐ choiceBound y :=
  congrAp2 powF (slice_length y j) (slice_base y j)

private theorem slice_at (c : PTm 2) (y i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (sliceBody c) i (sliceData y j) ≐
      inst2 c i y * eqb (key y i) j := by
  let p := sndT (sndT (sliceData y j))
  have pair : Γ ⊢[PRAAx] p ≐ pairT y j :=
    (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have py := (congrFst pair).eqTrans (fst_pair _ _)
  have pj := (congrSnd pair).eqTrans (snd_pair _ _)
  have code : Γ ⊢[PRAAx] key (fstT p) i ≐ key y i := by
    ipra_congr (key (var 0) (var 1) : PTm 2) with [py, .eqRefl i]
      using [subst_rankedWord, subst_fstT, subst_sndT]
  show Γ ⊢[PRAAx] Syn.subst ![i, sliceData y j] (sliceBody c) ≐ _
  simp only [sliceBody, PTm.subst_mul, subst_inst2, subst_eqb, subst_rankedWord, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (congrInst2 c (.eqRefl _) py) (Common.congrEqb code pj)

private theorem slice_parts (c : PTm 2) {y i j : PTm n}
    (h : Γ ⊢[PRAAx] neg (inst2 (sliceBody c) i (sliceData y j) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 c i y ≐ zero) ⋏ (key y i ≐ j) := by
  have mask := slice_at (Γ := Γ) c y i j
  refine .andI (.impI (.impE h.wk (mask.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0)))) ?_
  exact eq_of_eqb_ne (.impI (.impE h.wk (mask.wk.eqTrans (mul_eq_zero_of_right Prf.hyp0))))

/-- Active ordered selections have pairwise distinct rows. -/
def distinctChoices (c : PTm 2) (y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (choiceBound (Syn.shift y)) ⟶
    ((inst2 c (var 0) (Syn.shift y) ≐ zero) ⟶ .bot) ⟶
      distinct (choiceRows (Syn.shift y) (var 0)) (rowLength (Syn.shift y)))

ipra_subst distinctChoices [subst_ap2, subst_fstT, subst_sndT, subst_inst2, subst_distinct,
  TerminalRowMultiplicity.subst_digitRows, Syn.subst_shift, Syn.shift_subst]

/-- A bounded active ordered choice has distinct rows. -/
theorem distinct_choices_at (c : PTm 2) {y i : PTm n}
    (h : Γ ⊢[PRAAx] distinctChoices c y) (hi : Γ ⊢[PRAAx] lt i (choiceBound y))
    (active : Γ ⊢[PRAAx] neg (inst2 c i y ≐ zero)) :
    Γ ⊢[PRAAx] distinct (choiceRows y i) (rowLength y) := by
  have all := Prf.allE i (show Γ ⊢[PRAAx] Fm.all _ from h)
  simp only [Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_ap2, subst_inst2, subst_fstT,
    subst_sndT, subst_distinct, TerminalRowMultiplicity.subst_digitRows, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at all
  exact .impE (.impE all hi) active

private theorem shift_distinct_choices (c : PTm 2) {y : PTm n} (h : Γ ⊢[PRAAx] distinctChoices c y) :
    Γ.map Fm.shift ⊢[PRAAx] distinctChoices c (Syn.shift y) := by
  simpa only [Fm.shift, Syn.shift, subst_distinctChoices] using h.shift

private theorem key_rows {y i j : PTm n} (hb : Γ ⊢[PRAAx] le one (rowBase y))
    (hd : Γ ⊢[PRAAx] distinct (choiceRows y i) (rowLength y)) (hj : Γ ⊢[PRAAx] key y i ≐ j) :
    Γ ⊢[PRAAx] byRank (choiceRows y i) (rowLength y) ≐ choiceRows y j := by
  refine (ranked_word_rows hb hd).eqSymm.eqTrans ?_
  ipra_congr (TerminalRowMultiplicity.digitRows (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl (rowBase y), .eqRefl (rowLength y), hj] using [TerminalRowMultiplicity.subst_digitRows]

private theorem slice_choice (c : PTm 2) {y j : PTm n}
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (h : Γ ⊢[PRAAx] distinctChoices c y) :
    Γ ⊢[PRAAx] compatible (sliceBody c) (sliceData y j) (choiceRows y j) := by
  refine .allI (.impI (.impI ?_))
  let y' := Syn.shift y
  let j' := Syn.shift j
  let i : PTm (n + 1) := var 0
  let z := sliceData y' j'
  have zShift : Syn.shift (sliceData y j) = z := by
    simp only [z, y', j', Syn.shift, sliceData, subst_pairT, subst_fstT, subst_sndT]
  have qShift : Syn.shift (choiceRows y j) = choiceRows y' j' := by
    simp only [y', j', Syn.shift, TerminalRowMultiplicity.subst_digitRows, subst_fstT, subst_sndT]
  rw [zShift, qShift]
  let Δ := neg (inst2 (sliceBody c) i z ≐ zero) :: lt i (choiceBound z) :: Γ.map Fm.shift
  change Δ ⊢[PRAAx] distinct (choiceRows z i) (rowLength z) ⋏
    (byRank (choiceRows z i) (rowLength z) ≐ choiceRows y' j')
  have on : Δ ⊢[PRAAx] neg (inst2 (sliceBody c) i z ≐ zero) := Prf.hyp0
  have range : Δ ⊢[PRAAx] lt i (choiceBound z) := Prf.hyp1
  have parts := slice_parts c on
  have originalRange := lt_congr (.eqRefl _) (slice_bound y' j') range
  have hd := distinct_choices_at c (shift_distinct_choices c h).wk.wk originalRange parts.andE₁
  have hb' : Γ.map Fm.shift ⊢[PRAAx] le one (rowBase y') := by
    simpa only [y', Syn.shift, subst_fstT] using Order.shift_one_le hb
  have bEq := slice_base (Γ := Δ) y' j'
  have nEq := slice_length (Γ := Δ) y' j'
  have decoded : Δ ⊢[PRAAx] choiceRows z i ≐ choiceRows y' i := by
    ipra_congr (TerminalRowMultiplicity.digitRows (var 0) (var 1) (var 2) : PTm 3)
      with [bEq, nEq, .eqRefl i] using [TerminalRowMultiplicity.subst_digitRows]
  have hdSubst : Δ ⊢[PRAAx]
      (distinct (var 0) (var 1) : Fm PTm 2).subst ![choiceRows y' i, rowLength y'] := by
    simpa only [subst_distinct, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using hd
  have mapped := Prf.eqSubst (distinct (var 0) (var 1) : Fm PTm 2)
    ![choiceRows y' i, rowLength y'] ![choiceRows z i, rowLength z]
    (fun index => by fin_cases index; exact decoded.eqSymm; exact nEq.eqSymm) hdSubst
  have byRankEq : Δ ⊢[PRAAx] byRank (choiceRows z i) (rowLength z) ≐
      byRank (choiceRows y' i) (rowLength y') := by
    ipra_congr (byRank (var 0) (var 1) : PTm 2) with [decoded, nEq] using [subst_byRank]
  have ordered := key_rows hb'.wk.wk hd parts.andE₂
  exact .andI (by simpa only [subst_distinct, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        using mapped) (byRankEq.eqTrans ordered)

private theorem signed_indicator (A k j : PTm n) :
    Γ ⊢[PRAAx] sg (A * eqb k j) ≐ sg A * eqb k j := by
  refine .orE (eqb_cases k j) ?_ ?_
  · exact ((Common.congrSg (mul_eq_zero_of_right Prf.hyp0)).eqTrans sg_zero).eqTrans
      (mul_eq_zero_of_right Prf.hyp0).eqSymm
  · have oneEq : (eqb k j ≐ one) :: Γ ⊢[PRAAx] eqb k j ≐ one := Prf.hyp0
    exact (Common.congrSg ((congrMul (.eqRefl _) oneEq).eqTrans (Common.mul_one_right _))).eqTrans
      ((congrMul (.eqRefl _) oneEq).eqTrans (Common.mul_one_right _)).eqSymm

private theorem split_col_at (c w : PTm 2) (y i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (splitB c w)) i (pairT j y) ≐
      rowProduct w (choiceRows y i) (rowLength y) (sndT (sndT y)) *
        sg (inst2 (sliceBody c) i (sliceData y j)) := by
  rw [inst2_colB]
  refine (congrInst3 (splitB c w) (.eqRefl i) (fst_pair j y) (snd_pair j y)).eqTrans ?_
  rw [split_at, masked_row_weight_at]
  have mask := (Common.congrSg (slice_at (Γ := Γ) c y i j)).eqTrans (signed_indicator _ _ _)
  exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) mask.eqSymm)

/-- Product of the row weights encoded by a representative word. -/
abbrev canonicalWeight (w : PTm 2) (y j : PTm n) : PTm n :=
  rowProduct w (choiceRows y j) (rowLength y) (sndT (sndT y))

private theorem column_value (c w : PTm 2) {y i j : PTm n}
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (h : Γ ⊢[PRAAx] distinctChoices c y)
    (hi : Γ ⊢[PRAAx] lt i (choiceBound y)) :
    Γ ⊢[PRAAx] inst2 (colB (splitB c w)) i (pairT j y) ≐
      canonicalWeight w y j * inst2 (Foundations.InjectionCount.sgB (sliceBody c)) i (sliceData y j) := by
  rw [Foundations.InjectionCount.inst2_sgB]
  refine (split_col_at c w y i j).eqTrans ?_
  let bit := inst2 (sliceBody c) i (sliceData y j)
  refine .orE (eq_or_ne bit zero) ?_ ?_
  · have off : (bit ≐ zero) :: Γ ⊢[PRAAx] sg bit ≐ zero :=
      (Common.congrSg Prf.hyp0).eqTrans sg_zero
    exact (mul_eq_zero_of_right off).eqTrans (mul_eq_zero_of_right off).eqSymm
  let Δ := neg (bit ≐ zero) :: Γ
  have on : Δ ⊢[PRAAx] neg (inst2 (sliceBody c) i (sliceData y j) ≐ zero) := Prf.hyp0
  have parts := slice_parts c on
  have hd := distinct_choices_at c h.wk hi.wk parts.andE₁
  have same := key_rows hb.wk hd parts.andE₂
  have originally := row_product_by_rank w (choiceRows y i) (rowLength y) (sndT (sndT y)) hd
  have sorted : Δ ⊢[PRAAx] rowProduct w (byRank (choiceRows y i) (rowLength y)) (rowLength y)
      (sndT (sndT y)) ≐ canonicalWeight w y j :=
    congrAp2 _ (.eqRefl _) (congrPairT same (.eqRefl _))
  exact congrMul (originally.eqTrans sorted) (.eqRefl _)

private theorem grouped_weight_value (c w : PTm 2) (y j : PTm n)
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (h : Γ ⊢[PRAAx] distinctChoices c y) :
    Γ ⊢[PRAAx] groupedWeight c w y j ≐ canonicalWeight w y j *
      ap2 (sumF (Foundations.InjectionCount.sgB (sliceBody c))) (choiceBound y) (sliceData y j) := by
  refine sum_scale_bounded _ _ _ _ _ _ (.allI (.impI ?_))
  have base' : Γ.map Fm.shift ⊢[PRAAx] le one (rowBase (Syn.shift y)) := by
    simpa only [Syn.shift, subst_fstT] using Order.shift_one_le hb
  have hi : (lt (var 0) (choiceBound (Syn.shift y)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (choiceBound (Syn.shift y)) := Prf.hyp0
  simpa only [Syn.shift, subst_ap2, subst_pairT, subst_fstT, subst_sndT, sliceData, rowProduct,
    TerminalRowMultiplicity.subst_digitRows] using
      column_value c w (j := Syn.shift j) base'.wk (shift_distinct_choices c h).wk hi

private theorem slice_count (c : PTm 2) (y j : PTm n)
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (h : Γ ⊢[PRAAx] distinctChoices c y) :
    Γ ⊢[PRAAx] le (ap2 (sumF (Foundations.InjectionCount.sgB (sliceBody c))) (choiceBound y) (sliceData y j))
      (factorial (rowLength y)) := by
  have hz : Γ ⊢[PRAAx] le one (rowBase (sliceData y j)) :=
    le_congr (.eqRefl _) (slice_base y j).eqSymm hb
  have fEq : Γ ⊢[PRAAx] factorial (rowLength (sliceData y j)) ≐ factorial (rowLength y) := by
    ipra_congr (factorial (var 0) : PTm 1) with [slice_length y j] using [subst_factorial]
  exact le_congr (congrAp2 _ (slice_bound y j) (.eqRefl _)) fEq
    (ordered_choice_count_le (sliceBody c) hz (slice_choice c hb h))

/-- A grouped column is at most the weight of its rank word times the factorial of its length. -/
theorem grouped_weight_le_factorial (c w : PTm 2) (y j : PTm n)
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (h : Γ ⊢[PRAAx] distinctChoices c y) :
    Γ ⊢[PRAAx] le (groupedWeight c w y j)
      (canonicalWeight w y j * factorial (rowLength y)) :=
  le_congr (grouped_weight_value c w y j hb h).eqSymm (.eqRefl _)
    (mul_le_mul_left _ (slice_count c y j hb h))


/-- The bit indicating that the given rank word has an active ordered preimage. -/
def represented (c : PTm 2) (y j : PTm n) : PTm n :=
  exB (sliceBody c) (choiceBound y) (sliceData y j)

ipra_subst represented [exB, sliceData, subst_ap2, subst_pairT, subst_fstT, subst_sndT]

/-- The representative test is a Boolean bit. -/
theorem represented_cases (c : PTm 2) (y j : PTm n) :
    Γ ⊢[PRAAx] (represented c y j ≐ zero) ⋎ (represented c y j ≐ one) :=
  ex_cases (sliceBody c) (choiceBound y) (sliceData y j)

/-- The bounded search for an active ordered word with the given rank word. -/
def representativePreimage (c : PTm 2) (y j : PTm n) : PTm n :=
  wit (sliceBody c) (choiceBound y) (sliceData y j)

/-- The search reads an actual active ordered preimage for each attained representative. -/
theorem represented_preimage (c : PTm 2) {y j : PTm n}
    (on : Γ ⊢[PRAAx] represented c y j ≐ one) :
    let i := representativePreimage c y j
    Γ ⊢[PRAAx] lt i (choiceBound y) ⋏ neg (inst2 c i y ≐ zero) ⋏
      (rankedWord (rowBase y) (rowLength y) i ≐ j) := by
  have hit := ex_elim (sliceBody c) on
  exact .andI hit.andE₁ (slice_parts c hit.andE₂)

/-- Every retained representative is in increasing row order. -/
theorem represented_strict (c : PTm 2) {y j i r : PTm n}
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (h : Γ ⊢[PRAAx] distinctChoices c y)
    (on : Γ ⊢[PRAAx] represented c y j ≐ one)
    (hi : Γ ⊢[PRAAx] lt i r) (hr : Γ ⊢[PRAAx] lt r (rowLength y)) :
    Γ ⊢[PRAAx] lt (Foundations.MasterCertificate.entry (choiceRows y j) i)
      (Foundations.MasterCertificate.entry (choiceRows y j) r) := by
  have preimage := represented_preimage c on
  have hd := distinct_choices_at c h preimage.andE₁ preimage.andE₂.andE₁
  have same := key_rows hb hd preimage.andE₂.andE₂
  exact lt_congr (Foundations.SequenceComposition.entry_congr same (.eqRefl _))
    (Foundations.SequenceComposition.entry_congr same (.eqRefl _)) (by_rank_strict _ hd hi hr)

/-- The weight of a rank word counted once when present. The data parameter is `y`. -/
def representativeWeightB (c w : PTm 2) : PTm 2 :=
  canonicalWeight w (var 1) (var 0) * represented c (var 1) (var 0)

/-- Read a representative weight as its row product times the representative bit. -/
theorem representative_weight_at (c w : PTm 2) (y j : PTm n) :
    inst2 (representativeWeightB c w) j y = canonicalWeight w y j * represented c y j := by
  change Syn.subst ![j, y] (representativeWeightB c w) = _
  simp only [representativeWeightB, rowProduct, PTm.subst_mul, subst_ap2, subst_pairT,
    subst_fstT, subst_sndT, TerminalRowMultiplicity.subst_digitRows, subst_represented,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem empty_slice_count (c : PTm 2) {y j : PTm n}
    (off : Γ ⊢[PRAAx] represented c y j ≐ zero) :
    Γ ⊢[PRAAx] ap2 (sumF (Foundations.InjectionCount.sgB (sliceBody c))) (choiceBound y)
      (sliceData y j) ≐ zero := by
  refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
  rw [Foundations.InjectionCount.inst2_sgB]
  have off' : Γ.map Fm.shift ⊢[PRAAx] represented c (Syn.shift y) (Syn.shift j) ≐ zero := by
    simpa only [Fm.shift, Syn.shift, Fm.subst_eq, subst_represented, ConciseIPRA.PTm.subst_zero] using off.shift
  have hi : (lt (var 0) (choiceBound (Syn.shift y)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (choiceBound (Syn.shift y)) := Prf.hyp0
  simpa only [Syn.shift, subst_ap2, subst_pairT, subst_fstT, subst_sndT, sliceData] using
    (Common.congrSg (ex_none (sliceBody c) off'.wk hi)).eqTrans sg_zero

private theorem grouped_weight_le_representative (c w : PTm 2) (y j : PTm n)
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (h : Γ ⊢[PRAAx] distinctChoices c y) :
    Γ ⊢[PRAAx] le (groupedWeight c w y j)
      (factorial (rowLength y) * inst2 (representativeWeightB c w) j y) := by
  rw [representative_weight_at]
  refine .orE (ex_cases (sliceBody c) (choiceBound y) (sliceData y j)) ?_ ?_
  · have vanish := (grouped_weight_value c w y j hb h).wk.eqTrans
      (mul_eq_zero_of_right (empty_slice_count c Prf.hyp0))
    exact le_congr vanish.eqSymm (.eqRefl _) (zero_le _)
  · have oneCase : (represented c y j ≐ one) :: Γ ⊢[PRAAx] represented c y j ≐ one := Prf.hyp0
    have right := congrMul (.eqRefl (factorial (rowLength y)))
      ((congrMul (.eqRefl (canonicalWeight w y j)) oneCase).eqTrans (Common.mul_one_right _))
    exact le_congr (.eqRefl _) ((mul_comm _ _).eqTrans right.eqSymm)
      (grouped_weight_le_factorial c w y j hb h).wk

private def scaledRepresentativeB (c w : PTm 2) : PTm 2 :=
  factorial (rowLength (var 1)) * inst2 (representativeWeightB c w) (var 0) (var 1)

private theorem scaled_at (c w : PTm 2) (y j : PTm n) :
    inst2 (scaledRepresentativeB c w) j y =
      factorial (rowLength y) * inst2 (representativeWeightB c w) j y := by
  change Syn.subst ![j, y] (scaledRepresentativeB c w) = _
  simp only [scaledRepresentativeB, PTm.subst_mul, subst_factorial, subst_inst2,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The full ordered weight is bounded by the factorial times the weight of the distinct
increasing representatives that actually occur. -/
theorem ordered_weight_le_representatives (c w : PTm 2) (y : PTm n)
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (h : Γ ⊢[PRAAx] distinctChoices c y) :
    Γ ⊢[PRAAx] le (ap2 (sumF (maskedRowWeightB c w)) (choiceBound y) y)
      (factorial (rowLength y) * ap2 (sumF (representativeWeightB c w)) (choiceBound y) y) := by
  let B := choiceBound y
  have base' : Γ.map Fm.shift ⊢[PRAAx] le one (rowBase (Syn.shift y)) := by
    simpa only [Syn.shift, subst_fstT] using Order.shift_one_le hb
  have scaled : Γ ⊢[PRAAx] ap2 (sumF (scaledRepresentativeB c w)) B y ≐
      factorial (rowLength y) * ap2 (sumF (representativeWeightB c w)) B y := by
    refine sum_scale_bounded _ _ _ _ _ _ (.allI (.impI ?_))
    rw [scaled_at]
    simp only [Syn.shift, subst_factorial, subst_fstT, subst_sndT]
    exact .eqRefl _
  have bounded := sum_le_params (groupedWeightB c w) (scaledRepresentativeB c w) (pairT B y) y B
    (Γ := Γ) (.allI (.impI (by
      rw [scaled_at, shift_pairT]
      simpa only [B, Syn.shift, subst_ap2, subst_fstT, subst_sndT] using
        le_congr (pB_at (splitB c w) _ (choiceBound (Syn.shift y)) (Syn.shift y)).eqSymm (.eqRefl _)
          (grouped_weight_le_representative c w (Syn.shift y) (var 0)
            base'.wk (shift_distinct_choices c h).wk))))
  exact le_congr (grouped_weight_total c w y hb).eqSymm scaled bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGrouping
