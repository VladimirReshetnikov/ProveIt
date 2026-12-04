import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSupportTrace

/-!
# Label multiplicities of the actual retained filling trace

The product address is the Kronecker exponent of the sum of the
factor multiplicities. If the common radix exceeds the total factor
height, each label multiplicity can be read back without a carry.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingTraceLabelCounts

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open TerminalFillingPolynomialMinor (selectedLabelWord subst_selectedLabelWord term_address_as_label_power_sum)
open TerminalFillingKronecker (labelRange subst_labelRange labelCounts subst_labelCounts zeroCounts subst_zeroCounts
  mergeCounts subst_mergeCounts merged_counts_at substitutedExponent totalDegree zero_counts_exponent
  zero_counts_total_degree merge_counts_exponent merge_counts_total_degree label_power_sum_as_substitution
  label_counts_total_degree substituted_exponent_digit weightedLabels subst_weightedLabels weightedCounts
  subst_weightedCounts weighted_counts_zero weighted_counts_merge weighted_label_counts weighted_counts_congr)
open TerminalFillingSupportTrace (traceWord subst_traceWord traceAddress traceAddressSum subst_traceAddressSum
  trace_address_sum_zero trace_address_sum_succ coefficientSupported subst_coefficientSupported trace_addresses_recover_degree)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 360000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def factor (F d k : PTm n) : PTm n := entry F (monus d (succ k))
def factorHeight (F d k : PTm n) : PTm n := sndT (factor F d k)

ipra_subst factor [subst_entry, PTm.subst_monus, ConciseIPRA.PTm.subst_succ]
ipra_subst factorHeight [subst_sndT, subst_factor]

/-- Original labels asserted by the actual retained word at one
reverse trace step. -/
def factorLabels (F b d e k : PTm n) : PTm n :=
  let c := factor F d k
  let h := factorHeight F d k
  selectedLabelWord (fstT c) h (wordCode h (traceWord F b d e k)) h

ipra_subst factorLabels [subst_factor, subst_factorHeight, subst_selectedLabelWord, subst_fstT,
  subst_wordCode, subst_traceWord]

private def factorCounts (F b d e N k : PTm n) : PTm n :=
  labelCounts (factorLabels F b d e k) b (factorHeight F d k) N

ipra_subst factorCounts [subst_labelCounts, subst_factorLabels, subst_factorHeight]

private def traceData (F b d e N : PTm n) : PTm n := pairT (pairT F (pairT b (pairT d e))) N
private def countInitial : PTm 1 := zeroCounts (sndT (var 0))
private def countStep : PTm 3 :=
  let z := fstT (var 2)
  let N := sndT (var 2)
  mergeCounts (var 1)
    (factorCounts (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z))) (sndT (sndT (sndT z))) N (var 0)) N
private def countF : PR 2 := rec2 countInitial countStep

/-- The original variable-label multiplicities of all selected
entries read by the first (k) steps of the product trace. -/
def traceCounts (F b d e N k : PTm n) : PTm n := ap2 countF k (traceData F b d e N)

ipra_subst traceData [subst_pairT]
ipra_subst traceCounts [subst_ap2, subst_traceData]

private theorem trace_counts_zero (F b d e N : PTm n) : Γ ⊢[PRAAx]
    traceCounts F b d e N zero ≐ zeroCounts N := by
  refine (rec2_zero countInitial countStep (traceData F b d e N)).eqTrans ?_
  simp only [countInitial, subst_zeroCounts, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_congr (zeroCounts (var 0) : PTm 1) with [snd_pair (pairT F (pairT b (pairT d e))) N] using [traceData]

private theorem trace_counts_succ (F b d e N k : PTm n) : Γ ⊢[PRAAx]
    traceCounts F b d e N (succ k) ≐ mergeCounts (traceCounts F b d e N k) (factorCounts F b d e N k) N := by
  refine (rec2_succ countInitial countStep k (traceData F b d e N)).eqTrans ?_
  simp only [countStep, traceCounts, traceData, subst_mergeCounts, subst_factorCounts, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let z := pairT F (pairT b (pairT d e))
  have hz := fst_pair (Γ := Γ) z N
  have a := (congrFst hz).eqTrans (fst_pair F (pairT b (pairT d e)))
  have tail := (congrSnd hz).eqTrans (snd_pair F (pairT b (pairT d e)))
  have rest := tail.sndE
  ipra_congr (mergeCounts (var 0) (factorCounts (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) (var 5) : PTm 7)
    with [.eqRefl _, a, tail.fstE, rest.fstE, rest.sndE, snd_pair z N, .eqRefl k]
    using [countF, countStep, z]

/-- One trace step adds exactly the last factor's multiplicity at
each original label. -/
theorem trace_count_at_succ (F b d e N k i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (traceCounts F b d e N (succ k)) i ≐
      entry (traceCounts F b d e N k) i +
        entry (labelCounts (factorLabels F b d e k) b (sndT (entry F (monus d (succ k)))) N) i :=
  (entry_congr (trace_counts_succ F b d e N k) (.eqRefl i)).eqTrans
    (merged_counts_at (traceCounts F b d e N k) (factorCounts F b d e N k) N i hi)

private def heightBody : PTm 2 := factorHeight (fstT (var 1)) (sndT (var 1)) (var 0)

/-- The total height of the examined factors, counting every selected
entry once. -/
def traceHeightSum (F d k : PTm n) : PTm n := ap2 (sumF heightBody) k (pairT F d)

ipra_subst traceHeightSum [subst_ap2, subst_pairT]

private theorem height_sum_zero (F d : PTm n) : Γ ⊢[PRAAx] traceHeightSum F d zero ≐ zero :=
  sum_zero _ _

private theorem height_sum_succ (F d k : PTm n) : Γ ⊢[PRAAx]
    traceHeightSum F d (succ k) ≐ traceHeightSum F d k + factorHeight F d k := by
  refine (sum_succ heightBody k (pairT F d)).eqTrans (congrAdd (.eqRefl _) ?_)
  simp only [heightBody, subst_factorHeight, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (factorHeight (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair F d, snd_pair F d, .eqRefl k]

/-- All labels selected along this trace fit within the common
variable-label bound. -/
def traceLabelsBound (F b d e N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ labelRange
    (factorLabels (Syn.shift F) (Syn.shift b) (Syn.shift d) (Syn.shift e) (var 0))
    (factorHeight (Syn.shift F) (Syn.shift d) (var 0)) (Syn.shift N))

ipra_subst traceLabelsBound [Syn.subst_shift, Syn.shift_subst, subst_lt, subst_labelRange,
  subst_factorLabels, subst_factorHeight]

private theorem label_range_at (F b d e N k : PTm n) (h : Γ ⊢[PRAAx] traceLabelsBound F b d e N)
    (hk : Γ ⊢[PRAAx] lt k d) : Γ ⊢[PRAAx] labelRange (factorLabels F b d e k) (factorHeight F d k) N := by
  have gate : Γ ⊢[PRAAx] lt k d ⟶ labelRange (factorLabels F b d e k) (factorHeight F d k) N := by
    unfold traceLabelsBound at h
    ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_labelRange, subst_factorLabels, subst_factorHeight] using h.allE k
  exact .impE gate hk

private def countLaw (F b d e N k : PTm n) : Fm PTm n :=
  le k d ⟶ (substitutedExponent (traceCounts F b d e N k) b N ≐ traceAddressSum F b d e k) ⋏
    (totalDegree (traceCounts F b d e N k) N ≐ traceHeightSum F d k)

ipra_subst countLaw [subst_le, subst_traceCounts, subst_traceAddressSum, subst_traceHeightSum,
  TerminalFillingKronecker.substitutedExponent, TerminalFillingKronecker.totalDegree, subst_ap2,
  subst_pairT]

private theorem count_law_zero (F b d e N : PTm n) : Γ ⊢[PRAAx] countLaw F b d e N zero := by
  refine .impI (.andI ?_ ?_)
  · refine (Prf.eqTrans ?_ ((zero_counts_exponent b N).eqTrans (trace_address_sum_zero F b d e).eqSymm))
    ipra_congr (substitutedExponent (var 0) (var 1) (var 2) : PTm 3)
      with [trace_counts_zero (Γ := le zero d :: Γ) F b d e N, .eqRefl b, .eqRefl N]
      using [TerminalFillingKronecker.substitutedExponent, subst_ap2, subst_pairT]
  · refine (Prf.eqTrans ?_ ((zero_counts_total_degree N).eqTrans (height_sum_zero F d).eqSymm))
    ipra_congr (totalDegree (var 0) (var 1) : PTm 2) with [trace_counts_zero (Γ := le zero d :: Γ) F b d e N, .eqRefl N]
        using [TerminalFillingKronecker.totalDegree, subst_ap2]

private theorem count_law_step (F b d e N k : PTm n) (range : Γ ⊢[PRAAx] traceLabelsBound F b d e N)
    (hk : Γ ⊢[PRAAx] lt k d) (h : Γ ⊢[PRAAx] countLaw F b d e N k) :
    Γ ⊢[PRAAx] (substitutedExponent (traceCounts F b d e N (succ k)) b N ≐ traceAddressSum F b d e (succ k)) ⋏
      (totalDegree (traceCounts F b d e N (succ k)) N ≐ traceHeightSum F d (succ k)) := by
  let A := traceCounts F b d e N k
  let B := factorCounts F b d e N k
  let c := factor F d k
  let m := factorHeight F d k
  have old := Prf.impE h (le_trans (le_succ_self _) hk)
  have hb := label_range_at F b d e N k range hk
  have factorAddress : Γ ⊢[PRAAx] substitutedExponent B b N ≐ traceAddress F b d e k := by
    exact (label_power_sum_as_substitution (factorLabels F b d e k) b m N hb).eqSymm.eqTrans
      (term_address_as_label_power_sum (fstT c) b m (wordCode m (traceWord F b d e k)) m).eqSymm
  have factorTotal : Γ ⊢[PRAAx] totalDegree B N ≐ m :=
    label_counts_total_degree (factorLabels F b d e k) b m N hb
  have step := trace_counts_succ (Γ := Γ) F b d e N k
  refine .andI ?_ ?_
  · refine Prf.eqTrans ?_ ((merge_counts_exponent A B b N).eqTrans
      ((congrAdd old.andE₁ factorAddress).eqTrans (trace_address_sum_succ F b d e k).eqSymm))
    ipra_congr (substitutedExponent (var 0) (var 1) (var 2) : PTm 3) with [step, .eqRefl b, .eqRefl N]
        using [TerminalFillingKronecker.substitutedExponent, subst_ap2, subst_pairT]
  · refine Prf.eqTrans ?_ ((merge_counts_total_degree A B N).eqTrans
      ((congrAdd old.andE₂ factorTotal).eqTrans (height_sum_succ F d k).eqSymm))
    ipra_congr (totalDegree (var 0) (var 1) : PTm 2) with [step, .eqRefl N]
        using [TerminalFillingKronecker.totalDegree, subst_ap2]

/-- The accumulated multiplicity exponent is the actual address sum.
The total multiplicity is exactly the total selected height. -/
theorem trace_count_invariant (F b d e N k : PTm n) (range : Γ ⊢[PRAAx] traceLabelsBound F b d e N)
    (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] (substitutedExponent (traceCounts F b d e N k) b N ≐ traceAddressSum F b d e k) ⋏
      (totalDegree (traceCounts F b d e N k) N ≐ traceHeightSum F d k) := by
  have shifted : Γ.map Fm.shift ⊢[PRAAx] traceLabelsBound (Syn.shift F) (Syn.shift b) (Syn.shift d)
      (Syn.shift e) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_traceLabelsBound] using range.shift
  have all : Γ ⊢[PRAAx] .all (countLaw (Syn.shift F) (Syn.shift b) (Syn.shift d) (Syn.shift e)
      (Syn.shift N) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial, trivial⟩) [subst_countLaw]
    · exact count_law_zero _ _ _ _ _
    · exact .impI (count_law_step _ _ _ _ _ _ shifted.wk.wk Prf.hyp0 Prf.hyp1)
  have gate : Γ ⊢[PRAAx] countLaw F b d e N k := by
    simpa only [subst_countLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE k
  exact .impE gate hk

/-- Read an original variable multiplicity from a nonzero
coefficient of the actual filling product. The radix bound is stated
on the total factor height. -/
theorem trace_digit_of_supported_degree (F d e N T i : PTm n)
    (h : Γ ⊢[PRAAx] coefficientSupported F (succ T) d e)
    (range : Γ ⊢[PRAAx] traceLabelsBound F (succ T) d e N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F d d) T) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dg (succ T) i e ≐ entry (traceCounts F (succ T) d e N d) i := by
  let A := traceCounts F (succ T) d e N d
  have result := trace_count_invariant F (succ T) d e N d range (le_refl _)
  have input : Γ ⊢[PRAAx] substitutedExponent A (succ T) N ≐ e :=
    result.andE₁.eqTrans (trace_addresses_recover_degree F (succ T) d e h)
  have total : Γ ⊢[PRAAx] le (totalDegree A N) T := le_congr result.andE₂.eqSymm (.eqRefl _) radix
  exact (congrAp2 remF (congrAp2 quoF input.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
    (substituted_exponent_digit A T N i total hi)

private def weightData (F b d e x : PTm n) : PTm n := pairT F (pairT b (pairT d (pairT e x)))

private def weightBody (g : PTm 2) : PTm 2 :=
  let z := var 1
  let F := fstT z
  let b := fstT (sndT z)
  let d := fstT (sndT (sndT z))
  let e := fstT (sndT (sndT (sndT z)))
  let x := sndT (sndT (sndT (sndT z)))
  weightedLabels g (factorLabels F b d e (var 0)) x (factorHeight F d (var 0))

/-- The sum over trace steps of the weights of each factor's original
variable labels. -/
def traceLabelWeightSum (g : PTm 2) (F b d e x k : PTm n) : PTm n :=
  ap2 (sumF (weightBody g)) k (weightData F b d e x)

ipra_subst weightData [subst_pairT]
ipra_subst traceLabelWeightSum [subst_ap2, subst_weightData]

private theorem label_weight_sum_zero (g : PTm 2) (F b d e x : PTm n) : Γ ⊢[PRAAx]
    traceLabelWeightSum g F b d e x zero ≐ zero :=
  sum_zero _ _

private theorem weight_body_at (g : PTm 2) (F b d e x k : PTm n) : Γ ⊢[PRAAx]
    inst2 (weightBody g) k (weightData F b d e x) ≐ weightedLabels g (factorLabels F b d e k) x (factorHeight F d k) := by
  simp only [weightBody, weightData, inst2, subst_weightedLabels, subst_factorLabels, subst_factorHeight, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) F (pairT b (pairT d (pairT e x)))
  have rest := tail.sndE
  have last := rest.sndE
  ipra_congr (weightedLabels g (factorLabels (var 0) (var 1) (var 2) (var 3) (var 5))
    (var 4) (factorHeight (var 0) (var 2) (var 5)) : PTm 6)
    with [fst_pair _ _, tail.fstE, rest.fstE, last.fstE, last.sndE, .eqRefl k]

private theorem label_weight_sum_succ (g : PTm 2) (F b d e x k : PTm n) : Γ ⊢[PRAAx]
    traceLabelWeightSum g F b d e x (succ k) ≐ traceLabelWeightSum g F b d e x k +
      weightedLabels g (factorLabels F b d e k) x (factorHeight F d k) :=
  (sum_succ (weightBody g) k (weightData F b d e x)).eqTrans
    (congrAdd (.eqRefl _) (weight_body_at g F b d e x k))

/-- Replace each weighted factor of the actual trace sum by an equal
term. -/
theorem trace_label_weight_sum_congr (g f : PTm 2) (F b d e x y k : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      weightedLabels g (factorLabels (Syn.shift F) (Syn.shift b) (Syn.shift d) (Syn.shift e) (var 0))
        (Syn.shift x) (factorHeight (Syn.shift F) (Syn.shift d) (var 0)) ≐ inst2 f (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] traceLabelWeightSum g F b d e x k ≐ ap2 (sumF f) k y := by
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
  simpa only [Δ, Syn.shift, subst_weightData] using
    (weight_body_at (Γ := Δ) g (Syn.shift F) (Syn.shift b) (Syn.shift d) (Syn.shift e) (Syn.shift x) (var 0)).eqTrans
      (.impE h.allOpen.wk Prf.hyp0)

private def traceWeightLaw (g : PTm 2) (F b d e N x k : PTm n) : Fm PTm n :=
  le k d ⟶ weightedCounts g (traceCounts F b d e N k) x N ≐ traceLabelWeightSum g F b d e x k

ipra_subst traceWeightLaw [subst_le, subst_weightedCounts, subst_traceCounts, subst_traceLabelWeightSum]

private theorem trace_weight_zero (g : PTm 2) (F b d e N x : PTm n) :
    Γ ⊢[PRAAx] traceWeightLaw g F b d e N x zero := by
  refine .impI (Prf.eqTrans ?_ ((weighted_counts_zero g x N).eqTrans (label_weight_sum_zero g F b d e x).eqSymm))
  ipra_congr (weightedCounts g (var 0) (var 1) (var 2) : PTm 3)
    with [trace_counts_zero (Γ := le zero d :: Γ) F b d e N, .eqRefl x, .eqRefl N]

private theorem trace_weight_step (g : PTm 2) (F b d e N x k : PTm n)
    (range : Γ ⊢[PRAAx] traceLabelsBound F b d e N)
    (hk : Γ ⊢[PRAAx] lt k d) (h : Γ ⊢[PRAAx] traceWeightLaw g F b d e N x k) :
    Γ ⊢[PRAAx] weightedCounts g (traceCounts F b d e N (succ k)) x N ≐
      traceLabelWeightSum g F b d e x (succ k) := by
  let A := traceCounts F b d e N k
  let B := factorCounts F b d e N k
  have add := weighted_counts_merge (Γ := Γ) g A B x N
  have old := Prf.impE h (le_trans (le_succ_self _) hk)
  have weight := weighted_label_counts g (factorLabels F b d e k) b x (factorHeight F d k) N
    (label_range_at F b d e N k range hk)
  refine Prf.eqTrans ?_ (add.eqTrans ((congrAdd old weight).eqTrans (label_weight_sum_succ g F b d e x k).eqSymm))
  ipra_congr (weightedCounts g (var 0) (var 1) (var 2) : PTm 3)
    with [trace_counts_succ F b d e N k, .eqRefl x, .eqRefl N]

/-- The weight of the merged multiplicities is the sum of the weights
of the actual factor words. -/
theorem trace_weighted_counts (g : PTm 2) (F b d e N x k : PTm n)
    (range : Γ ⊢[PRAAx] traceLabelsBound F b d e N) (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] weightedCounts g (traceCounts F b d e N k) x N ≐ traceLabelWeightSum g F b d e x k := by
  have shifted : Γ.map Fm.shift ⊢[PRAAx] traceLabelsBound (Syn.shift F) (Syn.shift b) (Syn.shift d)
      (Syn.shift e) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_traceLabelsBound] using range.shift
  have all : Γ ⊢[PRAAx] .all (traceWeightLaw g (Syn.shift F) (Syn.shift b) (Syn.shift d)
      (Syn.shift e) (Syn.shift N) (Syn.shift x) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_traceWeightLaw]
    · exact trace_weight_zero _ _ _ _ _ _ _
    · exact .impI (trace_weight_step _ _ _ _ _ _ _ _ shifted.wk.wk Prf.hyp0 Prf.hyp1)
  have gate : Γ ⊢[PRAAx] traceWeightLaw g F b d e N x k := by
    simpa only [subst_traceWeightLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE k
  exact .impE gate hk

private def digitBody : PTm 2 := dg (fstT (var 1)) (var 0) (sndT (var 1))

/-- Read the first (N) multiplicity digits of a numerical degree. -/
def degreeCounts (b e N : PTm n) : PTm n := sequence digitBody N (pairT b e)

ipra_subst degreeCounts [subst_sequence, subst_pairT]

private theorem degree_counts_at (b e N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (degreeCounts b e N) i ≐ dg b i e := by
  refine (sequence_decode digitBody hi).eqTrans ?_
  simp only [digitBody, inst2, dg, pw, subst_ap2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (dg (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair b e, .eqRefl i, snd_pair b e] using [dg, pw, subst_ap2, subst_pairT]

/-- A weight read from a supported product degree equals the sum of
that weight over all labels of the actual retained factor words. -/
theorem weighted_degree_of_supported_filling (g : PTm 2) (F d e N T x : PTm n)
    (h : Γ ⊢[PRAAx] coefficientSupported F (succ T) d e)
    (range : Γ ⊢[PRAAx] traceLabelsBound F (succ T) d e N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F d d) T) :
    Γ ⊢[PRAAx] weightedCounts g (degreeCounts (succ T) e N) x N ≐
      traceLabelWeightSum g F (succ T) d e x d := by
  refine (weighted_counts_congr g _ _ x N (.allI (.impI ?_))).eqTrans
    (trace_weighted_counts g F (succ T) d e N x d range (le_refl _))
  let F' := Syn.shift F
  let d' := Syn.shift d
  let e' := Syn.shift e
  let N' := Syn.shift N
  let T' := Syn.shift T
  let i : PTm (n+1) := var 0
  let Δ := lt i N' :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] coefficientSupported F' (succ T') d' e' := by
    simpa only [Δ, F', T', d', e', Syn.shift, Fm.shift, subst_coefficientSupported,
      ConciseIPRA.PTm.subst_succ] using h.shift.wk
  have hr : Δ ⊢[PRAAx] traceLabelsBound F' (succ T') d' e' N' := by
    simpa only [Δ, F', T', d', e', N', Syn.shift, Fm.shift, subst_traceLabelsBound,
      ConciseIPRA.PTm.subst_succ] using range.shift.wk
  have hb : Δ ⊢[PRAAx] le (traceHeightSum F' d' d') T' := by
    simpa only [Δ, F', d', T', Syn.shift, subst_traceHeightSum] using (Order.shift_le radix).wk
  simpa only [Δ, F', d', e', N', T', i, Syn.shift, subst_degreeCounts, subst_traceCounts,
    ConciseIPRA.PTm.subst_succ] using (degree_counts_at (Γ := Δ) (succ T') e' N' i Prf.hyp0).eqTrans
      (trace_digit_of_supported_degree F' d' e' N' T' i hs hr hb Prf.hyp0)

/-- The original-order factor height body. -/
def forwardHeightBody : PTm 2 := sndT (entry (var 1) (var 0))

private theorem height_body_at (F d k : PTm n) :
    Γ ⊢[PRAAx] inst2 heightBody k (pairT F d) ≐ factorHeight F d k := by
  simp only [heightBody, inst2, subst_factorHeight, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (factorHeight (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair F d, snd_pair F d, .eqRefl k]

/-- Summing the heights in reverse trace order reads the same total
as summing the heights in the original filling order. -/
theorem full_trace_height_sum (F d : PTm n) : Γ ⊢[PRAAx]
    traceHeightSum F d d ≐ ap2 (sumF forwardHeightBody) d F := by
  refine (sum_congr_bounded heightBody _ _ _ _ (.allI (.impI ?_))).eqTrans
    (sum_reflect forwardHeightBody d F).eqSymm
  let F' := Syn.shift F
  let d' := Syn.shift d
  let i : PTm (n+1) := var 0
  let Δ := lt i d' :: Γ.map Fm.shift
  have reflected : Δ ⊢[PRAAx] inst2 (rflBody forwardHeightBody) i (pairT d' F') ≐ factorHeight F' d' i := by
    rw [inst2_rflBody]
    simp only [forwardHeightBody, inst2, subst_sndT, subst_entry, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, factorHeight, factor]
    exact congrSnd (entry_congr (snd_pair d' F') (congrMonus (fst_pair d' F') (.eqRefl _)))
  simpa only [Δ, F', d', i, Syn.shift, subst_pairT] using
    (height_body_at (Γ := Δ) F' d' i).eqTrans reflected.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingTraceLabelCounts
