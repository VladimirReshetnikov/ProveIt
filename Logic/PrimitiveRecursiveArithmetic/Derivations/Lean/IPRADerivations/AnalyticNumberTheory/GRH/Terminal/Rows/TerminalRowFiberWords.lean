import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowIncreasing
import IPRADerivations.Analysis.Polynomials.Determinants.GaussianPolynomialDeterminant

/-!
# Compose a bounded choice word with a retained permutation

The base-`b` word reads digits of a chosen subset in the order given by
a permutation word. A distinct original choice is reconstructed by
composing its sorted word with the word of its computed ranks.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowFiberWords

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode tuple_coverage)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code code_lt dg_lt ev_curry_of_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (digit subst_digit digit_bound count distinct subst_distinct position subst_position encode_decode range_at)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open TerminalRowRanks (rankVector subst_rankVector rank_tuple)
open TerminalRowOrdering (entry_at_rank)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at rankedWord subst_rankedWord ranked_word_digit)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def compositionData (b N s w : PTm n) : PTm n := pairT b (pairT N (pairT s w))

ipra_subst compositionData [subst_pairT]

private def composedDigit (b N s w j : PTm n) : PTm n := coef b s (digit N w j)

ipra_subst composedDigit [coef, subst_ap2, subst_digit]

private def compositionBody : PTm 2 :=
  composedDigit (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1)))) (var 0)

private theorem composition_body_at (b N s w j : PTm n) :
    Γ ⊢[PRAAx] inst2 compositionBody j (compositionData b N s w) ≐ composedDigit b N s w j := by
  simp only [compositionBody, inst2, subst_composedDigit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := compositionData b N s w
  have first : Γ ⊢[PRAAx] fstT d ≐ b := fst_pair _ _
  have rest : Γ ⊢[PRAAx] sndT d ≐ pairT N (pairT s w) := snd_pair _ _
  have inner := (congrSnd rest).eqTrans (snd_pair N (pairT s w))
  ipra_congr (composedDigit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [first, (congrFst rest).eqTrans (fst_pair _ _), (congrFst inner).eqTrans (fst_pair _ _),
      (congrSnd inner).eqTrans (snd_pair _ _), .eqRefl j] using [subst_composedDigit]

/-- Encode `j ↦ s[w[j]]` in base `b`, with the permutation code in base `N`. -/
def permutedWord (b N s w : PTm n) : PTm n :=
  code compositionBody N b (compositionData b N s w)

ipra_subst permutedWord [code, subst_ap2, subst_pairT, subst_compositionData]

theorem permuted_word_bound (b N s w : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] lt (permutedWord b N s w) (pw b N) :=
  code_lt compositionBody (Common.pos_of_one_le hb) N _

/-- The packed word reads back exactly the chosen digit at the permuted position. -/
theorem permuted_word_at (b N s w j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coef b (permutedWord b N s w) j ≐ coef b s (digit N w j) := by
  have h := lt_congr (composition_body_at b N s w j).eqSymm (.eqRefl _)
    (dg_lt (Common.pos_of_one_le hb) (digit N w j) s)
  exact (ev_curry_of_lt compositionBody (Common.pos_of_one_le hb) hj h).eqTrans
    (composition_body_at b N s w j)

/-- The retained permutation number attached to the sorted choice. -/
def orderingOrdinal (b N u : PTm n) : PTm n := position (rankVector (digitRows b N u) N) N

ipra_subst orderingOrdinal [subst_position, subst_rankVector, subst_digitRows]

theorem ordering_ordinal_bound (b N u : PTm n) (h : Γ ⊢[PRAAx] distinct (digitRows b N u) N) :
    Γ ⊢[PRAAx] lt (orderingOrdinal b N u) (count N) :=
  (tuple_coverage _ _ (rank_tuple _ _ h)).andE₁

/-- The retained word at the computed ordinal reads each original row's rank. -/
theorem ordering_word_digit (b N u i : PTm n)
    (h : Γ ⊢[PRAAx] distinct (digitRows b N u) N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] digit N (wordCode N (orderingOrdinal b N u)) i ≐ entry (rankVector (digitRows b N u) N) i := by
  let V := rankVector (digitRows b N u) N
  have tuple := rank_tuple (digitRows b N u) N h
  have wordEq := (tuple_coverage V N tuple).andE₂
  exact (digit_congr (.eqRefl N) wordEq (.eqRefl i)).eqTrans (encode_decode V N i tuple.andE₂.andE₁ hi)

/-- An ordered choice is recovered from its increasing word and its retained permutation ordinal. -/
theorem permuted_word_of_ordering (b N u : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hu : Γ ⊢[PRAAx] lt u (pw b N)) (distinctRows : Γ ⊢[PRAAx] distinct (digitRows b N u) N) :
    Γ ⊢[PRAAx] permutedWord b N (rankedWord b N u) (wordCode N (orderingOrdinal b N u)) ≐ u := by
  refine word_ext hb (permuted_word_bound _ _ _ _ hb) hu ?_
  simp only [Syn.shift, coef, subst_permutedWord, subst_rankedWord, subst_wordCode, subst_orderingOrdinal]
  let b' := Syn.shift b
  let N' := Syn.shift N
  let u' := Syn.shift u
  let P := digitRows b' N' u'
  let V := rankVector P N'
  let i : PTm (n + 1) := var 0
  let Δ := lt i N' :: Γ.map Fm.shift
  have hh : Γ.map Fm.shift ⊢[PRAAx] distinct P N' := by
    simpa only [Fm.shift, Syn.shift, subst_distinct, subst_digitRows, b', N', u', P] using distinctRows.shift
  have hi : Δ ⊢[PRAAx] lt i N' := Prf.hyp0
  have positive : Δ ⊢[PRAAx] le one b' := (Order.shift_one_le hb).wk
  have rankBound := range_at V N' i (rank_tuple P N' hh.wk).andE₂.andE₁ hi
  have d := ordering_word_digit b' N' u' i hh.wk hi
  refine (permuted_word_at b' N' (rankedWord b' N' u') (wordCode N' (orderingOrdinal b' N' u')) i positive hi).eqTrans ?_
  refine (coef_congr (.eqRefl _) (.eqRefl _) d).eqTrans ?_
  exact (ranked_word_digit positive hh.wk rankBound).eqTrans
    ((entry_at_rank P hh.wk hi).eqTrans (digit_rows_at b' u' hi))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowFiberWords
