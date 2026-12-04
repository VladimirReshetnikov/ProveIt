import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthFiniteInvolution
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
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthFiniteInvolution (rem_sum_zero_of_involution_pairs rem_sum_add_zero_of_involution)
open HeckeColengthResidueDeterminant
  (productTerm subst_productTerm product_term_congr_cells signedResidueTerm subst_signedResidueTerm signed_residue_pair_zero
    residueDeterminant residue_determinant_as_signed_sum_at signed_residue_cross_pair_zero
    residue_determinant_coordinate_reduced)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (count subst_count digit parity subst_parity parity_cases digit_bound permutationBit checker_reflection retained_bound retained_valid)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse
  (inverse inverseRank subst_inverseRank digit_inverse_left)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverseParity (inverse_parity)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap
  (tau subst_tau tau_range tau_involution tau_congr tau_left tau_right tau_other digit_congr swapped_digit
    rankSwap subst_rankSwap retained_transport retained_parity_flip)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem retained_rank_under_shift {Δ : List (Fm PTm (k+1))} (m : PTm k) {s : PTm (k+1)}
    (h : Δ ⊢[PRAAx] lt s (Syn.shift (count m))) :
    Δ ⊢[PRAAx] lt s (count (Syn.shift m)) := by
  simpa only [Syn.shift, subst_count] using h

private theorem shift_live_adjacent {j m : PTm k} (h : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ.map Fm.shift ⊢[PRAAx] lt (succ (Syn.shift j)) (Syn.shift m) := by
  simpa only [Syn.shift, ConciseIPRA.PTm.subst_succ] using Order.shift_lt h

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

private theorem shift_agreement {A m j : PTm k} (h : Γ ⊢[PRAAx] equalResidueRows A m j (succ j)) :
    Γ.map Fm.shift ⊢[PRAAx] equalResidueRows (Syn.shift A) (Syn.shift m) (Syn.shift j) (succ (Syn.shift j)) := by
  simpa only [Fm.shift, Syn.shift, subst_equalResidueRows, ConciseIPRA.PTm.subst_succ] using h.shift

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
  have hs' : Δ ⊢[PRAAx] lt s' (count m') := (retained_rank_under_shift m (Order.shift_lt hs)).wk
  simpa only [Δ, A', m', j', s', Syn.shift, subst_wordCode, subst_rowSwapRank] using
    row_swap_same_cell A' m' j' s' (var 0) hs' (shift_live_adjacent hj).wk Prf.hyp0 (shift_agreement agree).wk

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

private def pairingData (q T D U A m j l : PTm k) : PTm k := pairVector 7 ![q,T,D,U,A,m,j,l]

ipra_subst pairingData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 8) : PTm k := pairVectorField 7 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 8) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 7 x i

private theorem field_at (q T D U A m j l : PTm k) (i : Fin 8) :
    Γ ⊢[PRAAx] field (pairingData q T D U A m j l) i ≐ ![q,T,D,U,A,m,j,l] i :=
  pairVectorField_eq 7 ![q,T,D,U,A,m,j,l] (.eqRefl _) i

private def pairedTermBody : PTm 2 :=
  signedResidueTerm (field (var 1) 0) (field (var 1) 1) (field (var 1) 2) (field (var 1) 3)
    (field (var 1) 4) (field (var 1) 5) (var 0) (field (var 1) 7)

private def pairedRankBody : PTm 2 := rowSwapRank (field (var 1) 5) (field (var 1) 6) (var 0)
private def pairedParityBody : PTm 2 := parity (field (var 1) 5) (wordCode (field (var 1) 5) (var 0))

private theorem paired_term_at (q T D U A m j l s : PTm k) :
    Γ ⊢[PRAAx] inst2 pairedTermBody s (pairingData q T D U A m j l) ≐ signedResidueTerm q T D U A m s l := by
  simp only [pairedTermBody, inst2, subst_signedResidueTerm, subst_field, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ipra_congr (signedResidueTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [field_at q T D U A m j l 0, field_at q T D U A m j l 1, field_at q T D U A m j l 2,
      field_at q T D U A m j l 3, field_at q T D U A m j l 4, field_at q T D U A m j l 5,
      .eqRefl s, field_at q T D U A m j l 7]

private theorem paired_rank_at (q T D U A m j l s : PTm k) :
    Γ ⊢[PRAAx] inst2 pairedRankBody s (pairingData q T D U A m j l) ≐ rowSwapRank m j s := by
  simp only [pairedRankBody, inst2, subst_rowSwapRank, subst_field, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ipra_congr (rowSwapRank (var 0) (var 1) (var 2) : PTm 3)
    with [field_at q T D U A m j l 5, field_at q T D U A m j l 6, .eqRefl s]

private theorem paired_parity_at (q T D U A m j l s : PTm k) :
    Γ ⊢[PRAAx] inst2 pairedParityBody s (pairingData q T D U A m j l) ≐ parity m (wordCode m s) := by
  simp only [pairedParityBody, inst2, subst_parity, subst_wordCode, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (parity (var 0) (wordCode (var 0) (var 1)) : PTm 2)
    with [field_at q T D U A m j l 5, .eqRefl s]

private theorem row_pair_rules_at (q T D U A m j l s : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt (succ j) m)
    (agree : Γ ⊢[PRAAx] productTerm q T D U A m (rowSwapRank m j s) ≐ productTerm q T D U A m s) :
    let x := pairingData q T D U A m j l
    let r := inst2 pairedRankBody s x
    let b := inst2 pairedParityBody s x
    Γ ⊢[PRAAx] (lt r (count m) ⋏ (inst2 pairedRankBody r x ≐ s)) ⋏
      (((b ≐ zero) ⋎ (b ≐ one)) ⋏ (inst2 pairedParityBody r x ≐ monus one b)) ⋏
      (rem (inst2 pairedTermBody r x + inst2 pairedTermBody s x) q ≐ zero) := by
  let x := pairingData q T D U A m j l
  let t := rowSwapRank m j s
  let r := inst2 pairedRankBody s x
  let b := inst2 pairedParityBody s x
  let a := parity m (wordCode m s)
  have hRank : Γ ⊢[PRAAx] r ≐ t := paired_rank_at q T D U A m j l s
  have hParity : Γ ⊢[PRAAx] b ≐ a := paired_parity_at q T D U A m j l s
  have bit : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one) :=
    .orE (parity_cases m (wordCode m s)) (.orI₁ (hParity.wk.eqTrans Prf.hyp0))
      (.orI₂ (hParity.wk.eqTrans Prf.hyp0))
  have live := lt_congr hRank.eqSymm (.eqRefl _) (row_swap_rank_bound m j s hs hj)
  have inverse := (congrInst2 pairedRankBody hRank (.eqRefl x)).eqTrans
    ((paired_rank_at q T D U A m j l t).eqTrans (row_swap_rank_involution m j s hs hj))
  have sign := (congrInst2 pairedParityBody hRank (.eqRefl x)).eqTrans
    ((paired_parity_at q T D U A m j l t).eqTrans ((row_swap_rank_parity m j s hs hj).eqTrans
      (congrMonus (.eqRefl _) hParity.eqSymm)))
  have pair := congrAdd ((congrInst2 pairedTermBody hRank (.eqRefl x)).eqTrans (paired_term_at q T D U A m j l t))
    (paired_term_at q T D U A m j l s)
  exact .andI (.andI live inverse) (.andI (.andI bit sign)
    ((congrAp2 remF pair (.eqRefl q)).eqTrans (signed_residue_pair_zero q T D U A m s t l hq
      (row_swap_rank_parity m j s hs hj) agree)))

/-- If adjacent row-label exchange preserves each retained product,
the same opposite-parity pairs cancel in the determinant coordinate. -/
theorem residue_determinant_zero_of_adjacent_paired_products (q T D U A m j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) (hj : Γ ⊢[PRAAx] lt (succ j) m)
    (agree : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (count m)) ⟶
      productTerm (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U) (Syn.shift A) (Syn.shift m)
        (rowSwapRank (Syn.shift m) (Syn.shift j) (var 0)) ≐
      productTerm (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U) (Syn.shift A) (Syn.shift m) (var 0))) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ zero := by
  let x := pairingData q T D U A m j l
  let q' := Syn.shift q
  let x' := Syn.shift x
  let s : PTm (k+1) := var 0
  let r := inst2 pairedRankBody s x'
  let b := inst2 pairedParityBody s x'
  have rules : Γ ⊢[PRAAx] .all (lt s (Syn.shift (count m)) ⟶
      (lt r (Syn.shift (count m)) ⋏ (inst2 pairedRankBody r x' ≐ s)) ⋏
      (((b ≐ zero) ⋎ (b ≐ one)) ⋏ (inst2 pairedParityBody r x' ≐ monus one b)) ⋏
      (rem (inst2 pairedTermBody r x' + inst2 pairedTermBody s x') q' ≐ zero)) := by
    refine .allI (.impI ?_)
    let Δ := lt s (Syn.shift (count m)) :: Γ.map Fm.shift
    let m' := Syn.shift m
    let j' := Syn.shift j
    have hs' : Δ ⊢[PRAAx] lt s (count m') := retained_rank_under_shift m Prf.hyp0
    have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
    have hj' : Δ ⊢[PRAAx] lt (succ j') m' := (shift_live_adjacent hj).wk
    have agree' := agree.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt s (Syn.shift (count m)))
    simpa only [Δ, s, x, x', q', m', j', r, b, Syn.shift, subst_count, subst_pairingData] using
      row_pair_rules_at q' (Syn.shift T) (Syn.shift D) (Syn.shift U) (Syn.shift A) m' j' (Syn.shift l)
        s hq' hs' hj' agree'
  refine (residue_determinant_as_signed_sum_at pairedTermBody q T D U A m l x hl ?_).eqTrans ?_
  · refine .allI (.impI ?_)
    simpa only [s, x, x', q', Syn.shift, subst_pairingData] using
      paired_term_at q' (Syn.shift T) (Syn.shift D) (Syn.shift U) (Syn.shift A) (Syn.shift m) (Syn.shift j)
        (Syn.shift l) (var 0)
  · apply rem_sum_zero_of_involution_pairs pairedTermBody pairedRankBody pairedParityBody q (count m) x hq
    · exact .allI (.impI ((rules.allOpen.wk.impE Prf.hyp0).andE₁))
    · exact .allI (.impI ((rules.allOpen.wk.impE Prf.hyp0).andE₂.andE₁))
    · exact .allI (.impI ((rules.allOpen.wk.impE Prf.hyp0).andE₂.andE₂))

/-- The original determinant coordinate vanishes when two adjacent
live residue rows agree. Involution masks sum each canceled pair once. -/
theorem residue_determinant_zero_of_adjacent_equal_rows (q T D U A m j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) (hj : Γ ⊢[PRAAx] lt (succ j) m)
    (agree : Γ ⊢[PRAAx] equalResidueRows A m j (succ j)) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ zero := by
  refine residue_determinant_zero_of_adjacent_paired_products q T D U A m j l hq hl hj (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  let m' := Syn.shift m
  let j' := Syn.shift j
  have hs' : Δ ⊢[PRAAx] lt (var 0) (count m') := retained_rank_under_shift m Prf.hyp0
  have hj' : Δ ⊢[PRAAx] lt (succ j') m' := (shift_live_adjacent hj).wk
  have agree' : Δ ⊢[PRAAx] equalResidueRows (Syn.shift A) m' j' (succ j') := (shift_agreement agree).wk
  exact adjacent_equal_row_product_pair (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U)
    (Syn.shift A) m' j' (var 0) hs' hj' agree'

private def exchangedCellBody : PTm 3 :=
  cell (fstT (var 2)) (tau (sndT (var 2)) (var 0)) (var 1)

/-- Exchange two adjacent residue rows in the original square table. -/
def exchangeResidueRows (A m j : PTm k) : PTm k :=
  table exchangedCellBody m m (pairT A j)

ipra_subst exchangeResidueRows [subst_table, subst_pairT]

theorem exchange_residue_rows_cell_at (A m j r c : PTm k)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] cell (exchangeResidueRows A m j) r c ≐ cell A (tau j r) c := by
  refine (table_lookup exchangedCellBody m m (pairT A j) r c hr hc).eqTrans ?_
  simp only [exchangedCellBody, subst_cell, subst_tau, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact entry_congr (entry_congr (fst_pair A j) (tau_congr (snd_pair A j) (.eqRefl r))) (.eqRefl c)

/-- A row exchange in the table has the same folded factors as the
row-label exchange of its retained rank in the original table. -/
theorem row_exchange_product_term (q T D U A m j s : PTm k)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] productTerm q T D U (exchangeResidueRows A m j) m s ≐
      productTerm q T D U A m (rowSwapRank m j s) := by
  refine product_term_congr_cells q T D U _ A m s (rowSwapRank m j s) (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let m' := Syn.shift m
  let j' := Syn.shift j
  let s' := Syn.shift s
  let A' := Syn.shift A
  let c : PTm (k+1) := var 0
  let r := digit m' (wordCode m' s') c
  have hc : Δ ⊢[PRAAx] lt c m' := Prf.hyp0
  have hs' : Δ ⊢[PRAAx] lt s' (count m') := (retained_rank_under_shift m (Order.shift_lt hs)).wk
  have hj' : Δ ⊢[PRAAx] lt (succ j') m' := (shift_live_adjacent hj).wk
  have hr : Δ ⊢[PRAAx] lt r m' := digit_bound m' (wordCode m' s') c hc
  have eq := (exchange_residue_rows_cell_at A' m' j' r c hr hc).eqTrans
    (cell_row_congr A' c (row_swap_rank_digit m' j' s' c hs' hj' hc).eqSymm)
  simpa only [Δ, c, r, m', j', s', A', Syn.shift, subst_wordCode, subst_rowSwapRank, subst_exchangeResidueRows] using eq

private def exchangeData (q T D U A m j l : PTm k) : PTm k :=
  pairT (pairingData q T D U A m j l) (pairingData q T D U (exchangeResidueRows A m j) m j l)

ipra_subst exchangeData [subst_pairingData, subst_exchangeResidueRows, subst_pairT]

private def originalTermBody : PTm 2 := inst2 pairedTermBody (var 0) (fstT (var 1))
private def exchangedTermBody : PTm 2 := inst2 pairedTermBody (var 0) (sndT (var 1))
private def exchangedRankBody : PTm 2 := inst2 pairedRankBody (var 0) (fstT (var 1))

private theorem original_term_at (q T D U A m j l s : PTm k) :
    Γ ⊢[PRAAx] inst2 originalTermBody s (exchangeData q T D U A m j l) ≐ signedResidueTerm q T D U A m s l := by
  change Γ ⊢[PRAAx] Syn.subst ![s, exchangeData q T D U A m j l] (inst2 pairedTermBody (var 0) (fstT (var 1))) ≐ _
  simp only [subst_inst2, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (congrInst2 pairedTermBody (.eqRefl s) (fst_pair _ _)).eqTrans (paired_term_at q T D U A m j l s)

private theorem exchanged_term_at (q T D U A m j l s : PTm k) :
    Γ ⊢[PRAAx] inst2 exchangedTermBody s (exchangeData q T D U A m j l) ≐
      signedResidueTerm q T D U (exchangeResidueRows A m j) m s l := by
  change Γ ⊢[PRAAx] Syn.subst ![s, exchangeData q T D U A m j l] (inst2 pairedTermBody (var 0) (sndT (var 1))) ≐ _
  simp only [subst_inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (congrInst2 pairedTermBody (.eqRefl s) (snd_pair _ _)).eqTrans
    (paired_term_at q T D U (exchangeResidueRows A m j) m j l s)

private theorem exchanged_rank_at (q T D U A m j l s : PTm k) :
    Γ ⊢[PRAAx] inst2 exchangedRankBody s (exchangeData q T D U A m j l) ≐ rowSwapRank m j s := by
  change Γ ⊢[PRAAx] Syn.subst ![s, exchangeData q T D U A m j l] (inst2 pairedRankBody (var 0) (fstT (var 1))) ≐ _
  simp only [subst_inst2, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (congrInst2 pairedRankBody (.eqRefl s) (fst_pair _ _)).eqTrans (paired_rank_at q T D U A m j l s)

private theorem exchange_rules_at (q T D U A m j l s : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    let x := exchangeData q T D U A m j l
    let r := inst2 exchangedRankBody s x
    Γ ⊢[PRAAx] (lt r (count m) ⋏ (inst2 exchangedRankBody r x ≐ s)) ⋏
      (rem (inst2 exchangedTermBody s x + inst2 originalTermBody r x) q ≐ zero) := by
  let x := exchangeData q T D U A m j l
  let r := inst2 exchangedRankBody s x
  let t := rowSwapRank m j s
  have hRank : Γ ⊢[PRAAx] r ≐ t := exchanged_rank_at q T D U A m j l s
  have live := lt_congr hRank.eqSymm (.eqRefl _) (row_swap_rank_bound m j s hs hj)
  have inverse := (congrInst2 exchangedRankBody hRank (.eqRefl x)).eqTrans
    ((exchanged_rank_at q T D U A m j l t).eqTrans (row_swap_rank_involution m j s hs hj))
  have terms := (congrAdd (exchanged_term_at q T D U A m j l s)
    ((congrInst2 originalTermBody hRank (.eqRefl x)).eqTrans (original_term_at q T D U A m j l t))).eqTrans
      (add_comm _ _)
  have pair := signed_residue_cross_pair_zero q T D U A (exchangeResidueRows A m j) m s t l hq
    (row_swap_rank_parity m j s hs hj) (row_exchange_product_term q T D U A m j s hs hj).eqSymm
  exact .andI (.andI live inverse) ((congrAp2 remF terms (.eqRefl q)).eqTrans pair)

/-- The original and exchanged determinants have opposite residues,
at every live output coordinate. -/
theorem residue_determinant_exchange_sum_zero (q T D U A m j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] rem (entry (residueDeterminant q T D U (exchangeResidueRows A m j) m) l +
      entry (residueDeterminant q T D U A m) l) q ≐ zero := by
  let x := exchangeData q T D U A m j l
  let x' := Syn.shift x
  let q' := Syn.shift q
  let s : PTm (k+1) := var 0
  let r := inst2 exchangedRankBody s x'
  have rules : Γ ⊢[PRAAx] .all (lt s (Syn.shift (count m)) ⟶
      (lt r (Syn.shift (count m)) ⋏ (inst2 exchangedRankBody r x' ≐ s)) ⋏
      (rem (inst2 exchangedTermBody s x' + inst2 originalTermBody r x') q' ≐ zero)) := by
    refine .allI (.impI ?_)
    let Δ := lt s (Syn.shift (count m)) :: Γ.map Fm.shift
    let m' := Syn.shift m
    let j' := Syn.shift j
    have hs' : Δ ⊢[PRAAx] lt s (count m') := retained_rank_under_shift m Prf.hyp0
    have hj' : Δ ⊢[PRAAx] lt (succ j') m' := (shift_live_adjacent hj).wk
    have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
    simpa only [Δ, s, x, x', q', m', j', r, Syn.shift, subst_count, subst_exchangeData] using
      exchange_rules_at q' (Syn.shift T) (Syn.shift D) (Syn.shift U) (Syn.shift A) m' j' (Syn.shift l) s hq' hs' hj'
  have original : Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ rem (ap2 (sumF originalTermBody) (count m) x) q := by
    refine residue_determinant_as_signed_sum_at originalTermBody q T D U A m l x hl (.allI (.impI ?_))
    simpa only [s, x, x', q', Syn.shift, subst_exchangeData] using
      original_term_at q' (Syn.shift T) (Syn.shift D) (Syn.shift U) (Syn.shift A) (Syn.shift m) (Syn.shift j)
        (Syn.shift l) (var 0)
  have exchanged : Γ ⊢[PRAAx] entry (residueDeterminant q T D U (exchangeResidueRows A m j) m) l ≐
      rem (ap2 (sumF exchangedTermBody) (count m) x) q := by
    refine residue_determinant_as_signed_sum_at exchangedTermBody q T D U (exchangeResidueRows A m j) m l x hl
      (.allI (.impI ?_))
    simpa only [s, x, x', q', Syn.shift, subst_exchangeData, subst_exchangeResidueRows] using
      exchanged_term_at q' (Syn.shift T) (Syn.shift D) (Syn.shift U) (Syn.shift A) (Syn.shift m) (Syn.shift j)
        (Syn.shift l) (var 0)
  refine (congrAp2 remF (congrAdd exchanged original) (.eqRefl q)).eqTrans
    ((rem_add_rems _ _ (Common.pos_of_one_le hq)).eqSymm.eqTrans ?_)
  apply rem_sum_add_zero_of_involution exchangedTermBody originalTermBody exchangedRankBody q (count m) x hq
  · exact .allI (.impI ((rules.allOpen.wk.impE Prf.hyp0).andE₁))
  · exact .allI (.impI ((rules.allOpen.wk.impE Prf.hyp0).andE₂))

/-- Detecting zero in a live determinant coordinate is invariant under
an adjacent row exchange of the actual residue table. -/
theorem residue_determinant_exchange_zero_iff (q T D U A m j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    let a := entry (residueDeterminant q T D U A m) l
    let b := entry (residueDeterminant q T D U (exchangeResidueRows A m j) m) l
    Γ ⊢[PRAAx] Fm.iff (a ≐ zero) (b ≐ zero) := by
  let E := exchangeResidueRows A m j
  let a := entry (residueDeterminant q T D U A m) l
  let b := entry (residueDeterminant q T D U E m) l
  have original := residue_determinant_coordinate_reduced q T D U A m l hq hl
  have changed := residue_determinant_coordinate_reduced q T D U E m l hq hl
  have pair := residue_determinant_exchange_sum_zero q T D U A m j l hq hl hj
  refine .iffI (.impI ?_) (.impI ?_)
  · have eq : (a ≐ zero) :: Γ ⊢[PRAAx] b+a ≐ b :=
      (congrAdd (.eqRefl b) Prf.hyp0).eqTrans (add_zero b)
    exact changed.wk.eqSymm.eqTrans ((congrAp2 remF eq.eqSymm (.eqRefl q)).eqTrans pair.wk)
  · have eq : (b ≐ zero) :: Γ ⊢[PRAAx] b+a ≐ a :=
      (congrAdd Prf.hyp0 (.eqRefl a)).eqTrans (zero_add a)
    exact original.wk.eqSymm.eqTrans ((congrAp2 remF eq.eqSymm (.eqRefl q)).eqTrans pair.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowPair
