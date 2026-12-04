import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingSelectedLabel

/-!
# Project actual filling degrees onto a shared source row

A label paired from a row and column contributes the column radix
power precisely when the row matches. A retained word containing
that row contributes one such power. A word missing it contributes
zero. The product projection is the sum over the actual trace.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingRowProjection

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit digit_bound distinct subst_distinct permutationBit)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse (digit_injective)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix paired_prefix_at source_row_injective)
open TerminalFillingPolynomialMinor (selectedLabelWord subst_selectedLabelWord selected_label_at)
open TerminalFillingKronecker (weightOfLabel weightedLabels subst_weightedLabels weighted_labels_body_at weightedCounts)
open TerminalFillingTraceLabelCounts (degreeCounts traceLabelWeightSum weighted_degree_of_supported_filling
  traceLabelsBound traceHeightSum)
open TerminalFillingSupportTrace (coefficientSupported)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A label contributes its column power only at the chosen row. -/
def rowWeight : PTm 2 :=
  eqb (fstT (var 0)) (fstT (var 1)) * pw (sndT (var 1)) (sndT (var 0))

private theorem paired_weight_at (r c u B : PTm n) :
    Γ ⊢[PRAAx] inst2 rowWeight (pairT r c) (pairT u B) ≐ eqb r u * pw B c := by
  simp only [rowWeight, inst2, PTm.subst_mul, subst_eqb, pw, subst_ap2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (Common.congrEqb (fst_pair r c) (fst_pair u B)) (congrPw (snd_pair u B) (snd_pair r c))

/-- The row projection of a factor word's original labels. -/
def wordRowProjection (E m W u B : PTm n) : PTm n :=
  weightedLabels rowWeight (selectedLabelWord E m W m) (pairT u B) m

ipra_subst wordRowProjection [subst_weightedLabels, subst_selectedLabelWord, subst_pairT]

private theorem word_row_body_at (E R m W u B i : PTm n)
    (layout : Γ ⊢[PRAAx] pairedPrefix E R m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] inst2 (weightOfLabel rowWeight) i (pairT (selectedLabelWord E m W m) (pairT u B)) ≐
      eqb (entry R (digit m W i)) u * pw B i := by
  have code := (selected_label_at E m W m i hi).eqTrans
    (paired_prefix_at E R m (digit m W i) i layout (digit_bound m W i hi) hi)
  exact (weighted_labels_body_at rowWeight _ _ _).eqTrans
    ((congrInst2 rowWeight code (.eqRefl _)).eqTrans (paired_weight_at _ _ _ _))

private theorem matches_at_chosen_column (R m W s k u i : PTm n)
    (perm : Γ ⊢[PRAAx] permutationBit m W ≐ one)
    (matchRow : Γ ⊢[PRAAx] digit m W k ≐ s)
    (hk : Γ ⊢[PRAAx] lt k m) (hi : Γ ⊢[PRAAx] lt i m)
    (distinctRows : Γ ⊢[PRAAx] distinct R m) (target : Γ ⊢[PRAAx] entry R s ≐ u) :
    Γ ⊢[PRAAx] eqb (entry R (digit m W i)) u ≐ eqb k i := by
  have hr := digit_bound m W i hi
  have hs := lt_congr matchRow (.eqRefl _) (digit_bound m W k hk)
  refine .orE (eq_or_ne k i) ?_ ?_
  · have rowEq : (k ≐ i) :: Γ ⊢[PRAAx] digit m W i ≐ digit m W k := by
      ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl m, .eqRefl W, Prf.hyp0.eqSymm]
    have equal := (entry_congr (.eqRefl R) (rowEq.eqTrans matchRow.wk)).eqTrans target.wk
    exact (eqb_of_eq equal).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
  · have noRow : neg (k ≐ i) :: Γ ⊢[PRAAx] neg (entry R (digit m W i) ≐ u) := by
      refine .impI (.impE Prf.hyp1 ?_)
      have rowEq : (entry R (digit m W i) ≐ u) :: neg (k ≐ i) :: Γ ⊢[PRAAx] entry R (digit m W i) ≐ entry R s :=
        Prf.eqTrans Prf.hyp0 target.wk.wk.eqSymm
      have same := source_row_injective R m (digit m W i) s distinctRows.wk.wk hr.wk.wk hs.wk.wk rowEq
      exact digit_injective m W k i perm.wk.wk hk.wk.wk hi.wk.wk (matchRow.wk.wk.eqTrans same.eqSymm)
    exact (eqb_of_ne noRow).eqTrans (eqb_of_ne Prf.hyp0).eqSymm

private def powerBody : PTm 2 := pw (var 1) (var 0)

private theorem power_body_at (B i : PTm n) : inst2 powerBody i B = pw B i := by
  simp only [powerBody, inst2, pw, subst_ap2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The projected weight of a word containing the restored row is
exactly the radix power of the matched column. -/
theorem word_row_projection_at_selected_column (E R m W s k u B : PTm n)
    (layout : Γ ⊢[PRAAx] pairedPrefix E R m) (distinctRows : Γ ⊢[PRAAx] distinct R m)
    (perm : Γ ⊢[PRAAx] permutationBit m W ≐ one) (matchRow : Γ ⊢[PRAAx] digit m W k ≐ s)
    (hk : Γ ⊢[PRAAx] lt k m) (target : Γ ⊢[PRAAx] entry R s ≐ u) :
    Γ ⊢[PRAAx] wordRowProjection E m W u B ≐ pw B k := by
  have pick := sum_delta (Γ := Γ) powerBody (x := B) hk
  rw [power_body_at] at pick
  refine (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans pick
  let E' := Syn.shift E
  let R' := Syn.shift R
  let m' := Syn.shift m
  let W' := Syn.shift W
  let s' := Syn.shift s
  let k' := Syn.shift k
  let u' := Syn.shift u
  let B' := Syn.shift B
  let i : PTm (n+1) := var 0
  let Δ := lt i m' :: Γ.map Fm.shift
  have layout' : Δ ⊢[PRAAx] pairedPrefix E' R' m' := by
    simpa only [Δ, E', R', m', Fm.shift, Syn.shift, subst_pairedPrefix] using layout.shift.wk
  have distinct' : Δ ⊢[PRAAx] distinct R' m' := by
    simpa only [Δ, R', m', Fm.shift, Syn.shift, subst_distinct] using distinctRows.shift.wk
  have perm' : Δ ⊢[PRAAx] permutationBit m' W' ≐ one := by
    simpa only [Δ, m', W', Fm.shift, Syn.shift, Fm.subst_eq, permutationBit, subst_ap2,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using perm.shift.wk
  have match' : Δ ⊢[PRAAx] digit m' W' k' ≐ s' := by
    simpa only [Δ, m', W', k', s', Fm.shift, Syn.shift, Fm.subst_eq, subst_digit] using matchRow.shift.wk
  have hk' : Δ ⊢[PRAAx] lt k' m' := by
    simpa only [Δ, k', m', Syn.shift] using (Order.shift_lt hk).wk
  have target' : Δ ⊢[PRAAx] entry R' s' ≐ u' := by
    simpa only [Δ, R', s', u', Fm.shift, Syn.shift, Fm.subst_eq, subst_entry] using target.shift.wk
  have actual := word_row_body_at E' R' m' W' u' B' i layout' Prf.hyp0
  have mark := matches_at_chosen_column R' m' W' s' k' u' i perm' match' hk' Prf.hyp0 distinct' target'
  have expected : Δ ⊢[PRAAx] inst2 (dB powerBody) i (pairT k' B') ≐ eqb k' i * pw B' i := by
    rw [inst2_dB, power_body_at]
    exact congrMul (Common.congrEqb (fst_pair k' B') (.eqRefl i)) (congrPw (snd_pair k' B') (.eqRefl i))
  simpa only [Δ, E', m', W', k', u', B', i, Syn.shift, subst_pairT, subst_selectedLabelWord] using
    actual.eqTrans ((congrMul mark (.eqRefl _)).eqTrans expected.eqSymm)

/-- The source row label does not occur in this prefix. -/
def rowAbsent (R m u : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ neg (entry (Syn.shift R) (var 0) ≐ Syn.shift u))

ipra_subst rowAbsent [Syn.subst_shift, Syn.shift_subst, subst_lt, subst_entry, subst_neg]

private theorem row_absent_at (R m u i : PTm n) (h : Γ ⊢[PRAAx] rowAbsent R m u)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] neg (entry R i ≐ u) := by
  have gate : Γ ⊢[PRAAx] lt i m ⟶ neg (entry R i ≐ u) := by
    unfold rowAbsent at h
    ipra_simpa_inst [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_neg] using h.allE i
  exact .impE gate hi

/-- A factor without the source row contributes zero to its
projection. -/
theorem word_row_projection_of_absent_row (E R m W u B : PTm n)
    (layout : Γ ⊢[PRAAx] pairedPrefix E R m) (absent : Γ ⊢[PRAAx] rowAbsent R m u) :
    Γ ⊢[PRAAx] wordRowProjection E m W u B ≐ zero := by
  refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
  let E' := Syn.shift E
  let R' := Syn.shift R
  let m' := Syn.shift m
  let W' := Syn.shift W
  let u' := Syn.shift u
  let B' := Syn.shift B
  let i : PTm (n+1) := var 0
  let Δ := lt i m' :: Γ.map Fm.shift
  have layout' : Δ ⊢[PRAAx] pairedPrefix E' R' m' := by
    simpa only [Δ, E', R', m', Fm.shift, Syn.shift, subst_pairedPrefix] using layout.shift.wk
  have absent' : Δ ⊢[PRAAx] rowAbsent R' m' u' := by
    simpa only [Δ, R', m', u', Fm.shift, Syn.shift, subst_rowAbsent] using absent.shift.wk
  have actual := word_row_body_at E' R' m' W' u' B' i layout' Prf.hyp0
  have mark := eqb_of_ne (row_absent_at R' m' u' (digit m' W' i) absent' (digit_bound _ _ _ Prf.hyp0))
  simpa only [Δ, E', m', W', u', B', i, Syn.shift, subst_pairT, subst_selectedLabelWord] using
    actual.eqTrans ((congrMul mark (.eqRefl _)).eqTrans (zero_mul _))

/-- The row projection read directly from a numerical fill degree. -/
def degreeRowProjection (b e N u B : PTm n) : PTm n :=
  weightedCounts rowWeight (degreeCounts b e N) (pairT u B) N

/-- The supported degree's row projection sums the row projections
of the actual factor words. -/
theorem supported_filling_row_projection (F d e N T u B : PTm n)
    (h : Γ ⊢[PRAAx] coefficientSupported F (succ T) d e)
    (range : Γ ⊢[PRAAx] traceLabelsBound F (succ T) d e N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F d d) T) :
    Γ ⊢[PRAAx] degreeRowProjection (succ T) e N u B ≐
      traceLabelWeightSum rowWeight F (succ T) d e (pairT u B) d :=
  weighted_degree_of_supported_filling rowWeight F d e N T (pairT u B) h range radix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingRowProjection
