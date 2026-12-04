import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterExponentSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterExponentPreservation
import IPRADerivations.Foundations.ConstantRadixPacking

/-! A separating exponent vector in the same radix encoding used by the
raw character verifier. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSeparatorDigits

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open RawExponentTableProgram (totientT rawDigit rawBound subst_totientT)
open RetainedCyclicCharacter (unitPower)
open RetainedCharacterSubgroupReturn (member member_congr)
open RetainedCharacterSubgroupScan (tableBody next subst_next scan)
open RetainedCharacterSubgroupScanCoverage (scan_all_units_iff)
open RetainedCharacterCyclicSeed (identityTable subst_identityTable cyclicTable cyclic_table_check cyclic_member_power)
open RetainedCharacterExponentScan (seedExponents subst_seedExponents scanExponents subst_scanExponents)
open RetainedCharacterExponentCheck (invariant exponent_bound_at)
open RetainedCharacterExponentInvariant (exp_scan_invariant)
open RetainedCharacterExponentSeed (seed_exp_check seed_separates)
open RetainedCharacterExponentPreservation (exp_scan_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def finalSupport (q u : PTm n) : PTm n := scan q (cyclicTable q u) q

def finalExponent (q u : PTm n) : PTm n := scanExponents q (cyclicTable q u) (seedExponents q u) q

private theorem subst_cyclicTable {m : ℕ} (σ : Fin n → PTm m) (q u : PTm n) :
    Syn.subst σ (cyclicTable q u) = cyclicTable (Syn.subst σ q) (Syn.subst σ u) := by
  simp only [cyclicTable,subst_next,subst_identityTable]

ipra_subst finalExponent [subst_scanExponents,subst_seedExponents,subst_cyclicTable]

theorem final_units_iff (q u a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (member tableBody (finalSupport q u) a) (lt a q ⋏ gcd a q ≐ one) :=
  scan_all_units_iff q (cyclicTable q u) a hq (cyclic_table_check q u hq hu)

theorem final_invariant (q u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] invariant q (finalSupport q u) (finalExponent q u) :=
  exp_scan_invariant q (cyclicTable q u) (seedExponents q u) q hq (cyclic_table_check q u hq hu)
    (seed_exp_check q u (Common.pos_of_two_le hq) hu)

theorem final_separates (q u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (hne : Γ ⊢[PRAAx] neg (rem u q ≐ rem one q)) :
    let e := inst2 tableBody (rem u q) (finalExponent q u)
    Γ ⊢[PRAAx] le one e ⋏ lt e (totientT q) := by
  let pos := Common.pos_of_two_le hq
  have hu' : Γ ⊢[PRAAx] member tableBody (cyclicTable q u) (rem u q) :=
    member_congr tableBody (cyclicTable q u) (congrAp2 remF (pw_one u) (.eqRefl q))
      (cyclic_member_power q u one pos hu)
  have keep := (exp_scan_preserves q (cyclicTable q u) (seedExponents q u) (rem u q) q hq
    (cyclic_table_check q u hq hu) (seed_exp_check q u pos hu) hu').andE₂
  have e := seed_separates q u pos hu hne
  exact .andI (le_congr (.eqRefl _) keep.eqSymm e.andE₁) (lt_congr keep.eqSymm (.eqRefl _) e.andE₂)

private def digit (q W a : PTm n) : PTm n := eqb (gcd a q) one * succ (inst2 tableBody a W)

private theorem subst_digit {m : ℕ} (σ : Fin n → PTm m) (q W a : PTm n) :
    Syn.subst σ (digit q W a) = digit (Syn.subst σ q) (Syn.subst σ W) (Syn.subst σ a) := by
  simp only [digit,PTm.subst_mul,subst_eqb,SievePairSum.subst_gcd',PTm.subst_succ,PTm.subst_zero,subst_inst2]

private def digitBody : PTm 2 := digit (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem digitBody_at (q W a : PTm n) :
    Γ ⊢[PRAAx] inst2 digitBody a (pairT q W) ≐ digit q W a := by
  simp only [inst2,digitBody,subst_digit,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair q W,snd_pair q W,.eqRefl a]
    using [subst_digit]

/-- The candidate in the original finite enumeration of raw exponent codes. -/
def raw (q u : PTm n) : PTm n := packed digitBody q (pairT q (finalExponent q u)) (succ (totientT q))

ipra_subst raw [subst_packed,subst_pairT,subst_finalExponent,subst_totientT]

private theorem digit_at_unit (q W a : PTm n) (hu : Γ ⊢[PRAAx] gcd a q ≐ one) :
    Γ ⊢[PRAAx] digit q W a ≐ succ (inst2 tableBody a W) :=
  (congrMul (eqb_of_eq hu) (.eqRefl _)).eqTrans (one_mul _)

private theorem digit_at_nonunit (q W a : PTm n) (hu : Γ ⊢[PRAAx] neg (gcd a q ≐ one)) :
    Γ ⊢[PRAAx] digit q W a ≐ zero :=
  (congrMul (eqb_of_ne hu) (.eqRefl _)).eqTrans (zero_mul _)

private theorem digit_bound_at (q u a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] lt (digit q (finalExponent q u) a) (succ (totientT q)) := by
  refine .orE (eq_or_ne (gcd a q) one) ?_ ?_
  · have h := (final_units_iff q u a hq.wk hu.wk).iffMpr (.andI ha.wk Prf.hyp0)
    have bound := exponent_bound_at q (finalSupport q u) (finalExponent q u) a
      (final_invariant q u hq.wk hu.wk).andE₂.andE₁ h
    exact lt_congr (digit_at_unit q (finalExponent q u) a Prf.hyp0).eqSymm (.eqRefl _) (Common.succ_le_succ bound)
  · exact lt_congr (digit_at_nonunit q (finalExponent q u) a Prf.hyp0).eqSymm (.eqRefl _) (zero_lt_succ _)

private theorem digit_bounds (q u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶
      lt (inst2 digitBody (var 0) (Syn.shift (pairT q (finalExponent q u)))) (Syn.shift (succ (totientT q)))) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_pairT,subst_finalExponent,PTm.subst_succ,subst_totientT]
  have hq' : Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift q) := by
    simpa only [Syn.shift,PTm.subst_succ,PTm.subst_zero] using LeanProofs.IPRA.Order.shift_le hq
  exact lt_congr (digitBody_at (Syn.shift q) (finalExponent (Syn.shift q) (Syn.shift u)) (var 0)).eqSymm
    (.eqRefl _) (digit_bound_at (Syn.shift q) (Syn.shift u) (var 0) hq'.wk (Gcd.shift_coprime hu).wk Prf.hyp0)

theorem raw_lt (q u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) : Γ ⊢[PRAAx] lt (raw q u) (rawBound q (totientT q)) :=
  packed_lt _ _ _ _ (digit_bounds q u hq hu)

private theorem raw_digit_at (q u a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] rawDigit (raw q u) (totientT q) a ≐ digit q (finalExponent q u) a :=
  (packed_digit digitBody q _ _ a (digit_bounds q u hq hu) ha).eqTrans (digitBody_at q _ a)

theorem raw_digit_at_unit (q u a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (ha : Γ ⊢[PRAAx] lt a q) (hunit : Γ ⊢[PRAAx] gcd a q ≐ one) :
    Γ ⊢[PRAAx] rawDigit (raw q u) (totientT q) a ≐ succ (inst2 tableBody a (finalExponent q u)) :=
  (raw_digit_at q u a hq hu ha).eqTrans (digit_at_unit q _ a hunit)

theorem raw_digit_at_nonunit (q u a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (ha : Γ ⊢[PRAAx] lt a q) (hunit : Γ ⊢[PRAAx] neg (gcd a q ≐ one)) :
    Γ ⊢[PRAAx] rawDigit (raw q u) (totientT q) a ≐ zero :=
  (raw_digit_at q u a hq hu ha).eqTrans (digit_at_nonunit q _ a hunit)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSeparatorDigits
