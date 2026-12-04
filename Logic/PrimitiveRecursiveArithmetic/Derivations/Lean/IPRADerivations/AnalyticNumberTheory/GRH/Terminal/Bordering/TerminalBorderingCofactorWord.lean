import IPRADerivations.Foundations.RuntimePermutationInsertionParity
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialMinor

/-!
# Transfer a final-position determinant word to the prefix cofactor

Appending the last pair leaves the selected prefix entries and the
permutation sign intact. In the actual polynomial address it adds
exactly the power of the final diagonal entry.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingCofactorWord

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode tuple_coverage)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (signPoint)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (qnegative)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit parity count position
  retained_valid checker_reflection)
open LeanProofs.IPRA.Foundations.RuntimePermutationInsertion (inserted insertedWord subst_insertedWord inserted_tuple)
open LeanProofs.IPRA.Foundations.RuntimePermutationInsertionParity
  (appended_digit appended_maximum appended_inversions)
open TerminalFillingPolynomialMinor (termAddress subst_termAddress exponentAt
  term_address_zero term_address_succ signedTermAtDegree)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 200000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def prefixAddressLaw (E b m W q : PTm n) : Fm PTm n :=
  le q m ⟶ termAddress E b (succ m) (insertedWord m m W) q ≐ termAddress E b m W q

ipra_subst prefixAddressLaw [subst_le, subst_termAddress, subst_insertedWord, ConciseIPRA.PTm.subst_succ]

private theorem exponent_congr (E b c : PTm n) {r r' : PTm n} (h : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] exponentAt E b r c ≐ exponentAt E b r' c := by
  ipra_congr (exponentAt (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl E, .eqRefl b, h, .eqRefl c]

private theorem appended_prefix_address (E b m W q : PTm n) (hq : Γ ⊢[PRAAx] le q m) :
    Γ ⊢[PRAAx] termAddress E b (succ m) (insertedWord m m W) q ≐ termAddress E b m W q := by
  have all : Γ ⊢[PRAAx] .all (prefixAddressLaw (Syn.shift E) (Syn.shift b) (Syn.shift m) (Syn.shift W) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_prefixAddressLaw]
    · exact .impI ((term_address_zero _ _ _ _).eqTrans (term_address_zero _ _ _ _).eqSymm)
    · refine .impI ?_
      refine (term_address_succ _ _ _ _ _).eqTrans ((congrAdd ?_ ?_).eqTrans (term_address_succ _ _ _ _ _).eqSymm)
      · exact .impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0)
      · exact exponent_congr _ _ _ (appended_digit _ _ _ Prf.hyp0)
  have gate : Γ ⊢[PRAAx] prefixAddressLaw E b m W q := by
    simpa only [subst_prefixAddressLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE q
  exact .impE gate hq

/-- The actual degree selected by an appended word is the cofactor
degree plus the final diagonal power. Both minors read the same label
table, with the smaller dimension selecting its prefix. -/
theorem appended_address (E b m W : PTm n) : Γ ⊢[PRAAx]
    termAddress E b (succ m) (insertedWord m m W) (succ m) ≐
      termAddress E b m W m + exponentAt E b m m := by
  refine (term_address_succ _ _ _ _ _).eqTrans (congrAdd ?_ ?_)
  · exact appended_prefix_address E b m W m (le_refl _)
  · exact exponent_congr E b m (appended_maximum m W)

/-- The ordinal of the word obtained by appending the last row and
last column to a retained prefix word. -/
def appendedRank (m t : PTm n) : PTm n := position (inserted m m (wordCode m t)) (succ m)

theorem appended_rank_spec (m t : PTm n) (ht : Γ ⊢[PRAAx] lt t (count m)) :
    Γ ⊢[PRAAx] lt (appendedRank m t) (count (succ m)) ⋏
      (wordCode (succ m) (appendedRank m t) ≐ insertedWord m m (wordCode m t)) :=
  tuple_coverage _ _ (inserted_tuple m m (wordCode m t) (Order.lt_succ_of_le (le_refl _))
    ((checker_reflection _ _).iffMpr (retained_valid _ _ ht)))

private theorem appended_sign (m W : PTm n) :
    Γ ⊢[PRAAx] signPoint (succ m) (insertedWord m m W) ≐ signPoint m W := by
  unfold signPoint parity
  ipra_congr (sel (var 0) (qnegative qone) qone : PTm 1) with [congrAp1 parF (appended_inversions m W)]

private theorem shifted_delta (d e a : PTm n) : Γ ⊢[PRAAx] delta (d + a) (e + a) ≐ delta d e := by
  refine .orE (eq_or_ne d e) ?_ ?_
  · have right := eqb_of_eq (Prf.hyp0 : (d ≐ e) :: Γ ⊢[PRAAx] d ≐ e)
    have left := eqb_of_eq (congrAdd (Prf.hyp0 : (d ≐ e) :: Γ ⊢[PRAAx] d ≐ e) (.eqRefl a))
    unfold delta
    ipra_congr (RationalArithmetic.select (var 0) GaussianRationalHorner.qzero qone : PTm 1)
      with [left.eqTrans right.eqSymm]
  · have right := eqb_of_ne (Prf.hyp0 : neg (d ≐ e) :: Γ ⊢[PRAAx] neg (d ≐ e))
    have notShift : neg (d ≐ e) :: Γ ⊢[PRAAx] neg (d + a ≐ e + a) :=
      .impI (.impE Prf.hyp1 (add_right_cancel Prf.hyp0))
    unfold delta
    ipra_congr (RationalArithmetic.select (var 0) GaussianRationalHorner.qzero qone : PTm 1)
      with [(eqb_of_ne notShift).eqTrans right.eqSymm]

/-- The final-position word has exactly the cofactor's signed
contribution at degrees differing by the restored diagonal power. -/
theorem appended_signed_term (E b m t e : PTm n) (ht : Γ ⊢[PRAAx] lt t (count m)) :
    Γ ⊢[PRAAx] signedTermAtDegree E b (succ m) (appendedRank m t) (e + exponentAt E b m m) ≐
      signedTermAtDegree E b m t e := by
  let W := wordCode m t
  let A := insertedWord m m W
  have read : Γ ⊢[PRAAx] wordCode (succ m) (appendedRank m t) ≐ A := (appended_rank_spec m t ht).andE₂
  have sign : Γ ⊢[PRAAx] signPoint (succ m) (wordCode (succ m) (appendedRank m t)) ≐ signPoint (succ m) A := by
    ipra_congr (signPoint (var 0) (var 1) : PTm 2) with [.eqRefl (succ m), read]
  have degree : Γ ⊢[PRAAx] termAddress E b (succ m) (wordCode (succ m) (appendedRank m t)) (succ m) ≐
      termAddress E b (succ m) A (succ m) := by
    ipra_congr (termAddress (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl E, .eqRefl b, .eqRefl (succ m), read, .eqRefl (succ m)]
  have sameDegree := degree.eqTrans (appended_address E b m W)
  unfold signedTermAtDegree
  refine qmul_congr (sign.eqTrans (appended_sign m W)) (Prf.eqTrans ?_ (shifted_delta (termAddress E b m W m) e (exponentAt E b m m)))
  ipra_congr (delta (var 0) (var 1) : PTm 2) with [sameDegree, .eqRefl _]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingCofactorWord
