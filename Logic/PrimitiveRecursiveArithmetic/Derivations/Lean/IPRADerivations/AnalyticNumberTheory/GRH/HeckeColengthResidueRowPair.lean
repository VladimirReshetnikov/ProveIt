import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminant
import IPRADerivations.Foundations.RuntimePermutationInverseParity

/-!
# Opposite-parity pairing for adjacent repeated residue rows

Conjugating the adjacent position exchange by inversion exchanges the
two adjacent row labels selected by any retained permutation. It
preserves the rank range, reverses parity, and is its own inverse.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowPair

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueDeterminant (productTerm product_term_congr_cells signedResidueTerm signed_residue_pair_zero)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (count subst_count digit parity subst_parity digit_bound permutationBit checker_reflection retained_bound retained_valid)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse
  (inverse inverseRank subst_inverseRank digit_inverse_left)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverseParity (inverse_parity)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap
  (tau tau_range tau_involution tau_congr tau_left tau_right tau_other digit_congr swapped_digit
    rankSwap subst_rankSwap retained_transport retained_parity_flip)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem retained_bit (m s : PTm k) (hs : Γ ⊢[PRAAx] lt s (count m)) :
    Γ ⊢[PRAAx] permutationBit m (wordCode m s) ≐ one :=
  (checker_reflection _ _).iffMpr (retained_valid m s hs)

/-- Exchange the two adjacent output row labels of a retained rank. -/
def rowSwapRank (m j s : PTm k) : PTm k := inverseRank m (rankSwap m j (inverseRank m s))

ipra_subst rowSwapRank [subst_inverseRank, subst_rankSwap]

theorem row_swap_rank_bound (m j s : PTm k)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] lt (rowSwapRank m j s) (count m) :=
  (Foundations.RuntimePermutationInverse.rank_transport _ _
    (retained_transport _ _ _ (Foundations.RuntimePermutationInverse.rank_transport _ _ hs).andE₁ hj).andE₁).andE₁

private theorem inverse_rank_congr (m : PTm k) {a b : PTm k} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] inverseRank m a ≐ inverseRank m b := by
  ipra_congr (inverseRank (var 0) (var 1) : PTm 2) with [.eqRefl m, h]

private theorem rank_swap_congr (m j : PTm k) {a b : PTm k} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] rankSwap m j a ≐ rankSwap m j b := by
  ipra_congr (rankSwap (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl m, .eqRefl j, h]

theorem row_swap_rank_involution (m j s : PTm k)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] rowSwapRank m j (rowSwapRank m j s) ≐ s := by
  let a := inverseRank m s
  let b := rankSwap m j a
  have ha : Γ ⊢[PRAAx] lt a (count m) := (Foundations.RuntimePermutationInverse.rank_transport m s hs).andE₁
  have hb : Γ ⊢[PRAAx] lt b (count m) := (retained_transport m j a ha hj).andE₁
  have middle := (rank_swap_congr m j (Foundations.RuntimePermutationInverse.rank_involution m b hb)).eqTrans
    (Foundations.RuntimeAdjacentPermutationSwap.rank_involution m j a ha hj)
  exact (inverse_rank_congr m middle).eqTrans (Foundations.RuntimePermutationInverse.rank_involution m s hs)

private theorem retained_inverse_parity (m s : PTm k) (hs : Γ ⊢[PRAAx] lt s (count m)) :
    Γ ⊢[PRAAx] parity m (wordCode m (inverseRank m s)) ≐ parity m (wordCode m s) := by
  have toInverse : Γ ⊢[PRAAx] parity m (wordCode m (inverseRank m s)) ≐ parity m (inverse m (wordCode m s)) := by
    unfold wordCode
    ipra_congr (parity (var 0) (var 1) : PTm 2)
      with [.eqRefl m, (Foundations.RuntimePermutationInverse.rank_transport m s hs).andE₂]
  exact toInverse.eqTrans (inverse_parity m (wordCode m s) (retained_bound m s hs) (retained_bit m s hs))

theorem row_swap_rank_parity (m j s : PTm k)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] parity m (wordCode m (rowSwapRank m j s)) ≐ monus one (parity m (wordCode m s)) := by
  let a := inverseRank m s
  let b := rankSwap m j a
  have ha : Γ ⊢[PRAAx] lt a (count m) := (Foundations.RuntimePermutationInverse.rank_transport m s hs).andE₁
  have hb : Γ ⊢[PRAAx] lt b (count m) := (retained_transport m j a ha hj).andE₁
  exact (retained_inverse_parity m b hb).eqTrans ((retained_parity_flip m j a ha hj).eqTrans
    (congrMonus (.eqRefl one) (retained_inverse_parity m s hs)))

/-- Every factor position sees exactly the swapped output row label. -/
theorem row_swap_rank_digit (m j s i : PTm k)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt (succ j) m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] digit m (wordCode m (rowSwapRank m j s)) i ≐ tau j (digit m (wordCode m s) i) := by
  let a := inverseRank m s
  let b := rankSwap m j a
  let w := wordCode m s
  let r := digit m w i
  let z := tau j r
  have aCode := Foundations.RuntimePermutationInverse.rank_transport m s hs
  have bCode := retained_transport m j a aCode.andE₁ hj
  have cCode := Foundations.RuntimePermutationInverse.rank_transport m b bCode.andE₁
  have hz : Γ ⊢[PRAAx] lt z m := tau_range m j r hj (digit_bound m w i hi)
  have bDigit : Γ ⊢[PRAAx] digit m (wordCode m b) z ≐ i :=
    (digit_congr (.eqRefl m) bCode.andE₂ (.eqRefl z)).eqTrans
      ((swapped_digit m (wordCode m a) j z hj hz).eqTrans
        ((digit_congr (.eqRefl m) aCode.andE₂ (tau_involution j r)).eqTrans
          (digit_inverse_left m w i (retained_bound m s hs) (retained_bit m s hs) hi)))
  exact (digit_congr (.eqRefl m) cCode.andE₂ bDigit.eqSymm).eqTrans
    (digit_inverse_left m (wordCode m b) z (retained_bound m b bCode.andE₁) (retained_bit m b bCode.andE₁) hz)

/-- The two coded residue rows agree at every live column. -/
def equalResidueRows (A m i j : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift A) (Syn.shift i) (var 0) ≐
    cell (Syn.shift A) (Syn.shift j) (var 0))

ipra_subst equalResidueRows [subst_cell, Syn.subst_shift, Syn.shift_subst]

private theorem equal_residue_rows_at (A m i j c : PTm k)
    (h : Γ ⊢[PRAAx] equalResidueRows A m i j) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] cell A i c ≐ cell A j c := by
  have atColumn : Γ ⊢[PRAAx] lt c m ⟶ cell A i c ≐ cell A j c := by
    ipra_simpa_inst [equalResidueRows, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_cell] using Prf.allE c h
  exact atColumn.impE hc

private theorem cell_row_congr (A c : PTm k) {i j : PTm k} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell A i c ≐ cell A j c :=
  entry_congr (entry_congr (.eqRefl A) h) (.eqRefl c)

private theorem row_swap_same_cell (A m j s i : PTm k)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt (succ j) m) (hi : Γ ⊢[PRAAx] lt i m)
    (agree : Γ ⊢[PRAAx] equalResidueRows A m j (succ j)) :
    Γ ⊢[PRAAx] cell A (digit m (wordCode m (rowSwapRank m j s)) i) i ≐ cell A (digit m (wordCode m s) i) i := by
  let r := digit m (wordCode m s) i
  have same := equal_residue_rows_at A m j (succ j) i agree hi
  refine (cell_row_congr A i (row_swap_rank_digit m j s i hs hj hi)).eqTrans ?_
  refine .orE (eq_or_ne r j) ?_ ?_
  · have e : (r ≐ j) :: Γ ⊢[PRAAx] r ≐ j := Prf.hyp0
    exact (cell_row_congr A i ((tau_congr (.eqRefl j) e).eqTrans (tau_left j))).eqTrans
      (same.wk.eqSymm.eqTrans (cell_row_congr A i e.eqSymm))
  · refine .orE (eq_or_ne r (succ j)) ?_ ?_
    · have e : (r ≐ succ j) :: neg (r ≐ j) :: Γ ⊢[PRAAx] r ≐ succ j := Prf.hyp0
      exact (cell_row_congr A i ((tau_congr (.eqRefl j) e).eqTrans (tau_right j))).eqTrans
        (same.wk.wk.eqTrans (cell_row_congr A i e.eqSymm))
    · exact cell_row_congr A i (tau_other j r Prf.hyp0.wk Prf.hyp0)

/-- Exchanging the two adjacent equal row labels preserves the same
literal determinant product, with all factor positions unchanged. -/
theorem adjacent_equal_row_product_pair (q T D U A m j s : PTm k)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt (succ j) m)
    (agree : Γ ⊢[PRAAx] equalResidueRows A m j (succ j)) :
    Γ ⊢[PRAAx] productTerm q T D U A m (rowSwapRank m j s) ≐ productTerm q T D U A m s := by
  refine product_term_congr_cells q T D U A A m (rowSwapRank m j s) s (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let m' := Syn.shift m
  let j' := Syn.shift j
  let s' := Syn.shift s
  have hs' : Δ ⊢[PRAAx] lt s' (count m') := by
    simpa only [Δ, s', m', Fm.shift, subst_lt, Syn.shift, subst_count] using hs.shift.wk
  have hj' : Δ ⊢[PRAAx] lt (succ j') m' := by
    simpa only [Δ, j', m', Fm.shift, subst_lt, Syn.shift, ConciseIPRA.PTm.subst_succ] using hj.shift.wk
  have agree' : Δ ⊢[PRAAx] equalResidueRows A' m' j' (succ j') := by
    simpa only [Δ, A', m', j', Fm.shift, Syn.shift, subst_equalResidueRows,
      ConciseIPRA.PTm.subst_succ] using agree.shift.wk
  simpa only [Δ, A', m', j', s', Syn.shift, subst_wordCode, subst_rowSwapRank] using
    row_swap_same_cell A' m' j' s' (var 0) hs' hj' Prf.hyp0 agree'

/-- The actual retained signed contributions of two adjacent equal
residue rows cancel in each opposite-parity pair. -/
theorem adjacent_equal_row_signed_pair_zero (q T D U A m j s l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt (succ j) m)
    (agree : Γ ⊢[PRAAx] equalResidueRows A m j (succ j)) :
    Γ ⊢[PRAAx] rem (signedResidueTerm q T D U A m (rowSwapRank m j s) l +
      signedResidueTerm q T D U A m s l) q ≐ zero :=
  signed_residue_pair_zero q T D U A m s (rowSwapRank m j s) l hq
    (row_swap_rank_parity m j s hs hj) (adjacent_equal_row_product_pair q T D U A m j s hs hj agree)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowPair
