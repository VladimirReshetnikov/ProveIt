import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterPrincipalCode
import IPRADerivations.Foundations.GuardedTotalization

/-! The original nonprincipal ordinals with their one principal entry
at `count q`. Multiplication returns an ordinal of this same family. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterAugmentedTable

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_cases bit_zero_iff bounded_reflection bit_subst formula_subst)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open GeneratedExponentTables (rawAt subst_rawAt count subst_count indexOfRaw indexOfRaw_lookup rawAt_bound retention_reflects)
open RawExponentTableProgram (rawDigit rawBound totientT subst_rawDigit subst_totientT)
open RawCharacterVerifier (nonprincipalSyntax validitySyntax nonzeroT digitMulT)
open RetainedCharacterDigitProduct (zero_bit zero_of_zero_bit)
open RetainedCharacterRawProduct (laws subst_laws retained_laws support_at rawProduct subst_rawProduct
  raw_product_bound raw_product_laws raw_product_digit)
open RetainedCharacterPrincipalCode (principalRaw subst_principalRaw principal_bound principal_digit principal_laws)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original nonprincipal codes, followed by the sole principal code. -/
def augmentedRaw (q o : PTm n) : PTm n := sel (eqb o (count q)) (principalRaw q) (rawAt q o)

ipra_subst augmentedRaw [sel,subst_count,subst_principalRaw,subst_rawAt]

theorem augmented_retained (q o : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] augmentedRaw q o ≐ rawAt q o := sel_zero (eqb_of_ne (Common.ne_of_lt ho))

theorem augmented_principal (q o : PTm n) (ho : Γ ⊢[PRAAx] o ≐ count q) :
    Γ ⊢[PRAAx] augmentedRaw q o ≐ principalRaw q := sel_one (eqb_of_eq ho)

private theorem laws_congr (q : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) (law : Γ ⊢[PRAAx] laws q A) :
    Γ ⊢[PRAAx] laws q B := by
  have c := Prf.eqSubst (Γ := Γ) (Ax := PRAAx) (laws (var 0) (var 1) : Fm PTm 2) ![q,A] ![q,B]
    (fun i => by fin_cases i; exact .eqRefl q; exact h)
  simpa only [subst_laws,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
    c (by simpa only [subst_laws,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using law)

theorem augmented_laws (q o : PTm n) (hq : Γ ⊢[PRAAx] le two q) (ho : Γ ⊢[PRAAx] lt o (succ (count q))) :
    Γ ⊢[PRAAx] laws q (augmentedRaw q o) := by
  refine .orE (LeanProofs.IPRA.Order.lt_succ_cases ho) ?_ ?_
  · exact laws_congr q (augmented_retained q o Prf.hyp0).eqSymm (retained_laws q o Prf.hyp0)
  · exact laws_congr q (augmented_principal q o Prf.hyp0).eqSymm (principal_laws q hq.wk)

theorem augmented_bound (q o : PTm n) (hq : Γ ⊢[PRAAx] le two q) (ho : Γ ⊢[PRAAx] lt o (succ (count q))) :
    Γ ⊢[PRAAx] lt (augmentedRaw q o) (rawBound q (totientT q)) := by
  refine .orE (LeanProofs.IPRA.Order.lt_succ_cases ho) ?_ ?_
  · exact lt_congr (augmented_retained q o Prf.hyp0).eqSymm (.eqRefl _) (rawAt_bound q o Prf.hyp0)
  · exact lt_congr (augmented_principal q o Prf.hyp0).eqSymm (.eqRefl _) (principal_bound q (Common.pos_of_two_le hq.wk))

private def nonprincipalTest : BFm 2 := .ex (var 0) (nonprincipalSyntax (var 1) (totientT (var 0)))

private def hasNonprincipal (q A : PTm n) : Fm PTm n := formula (.ex q (nonprincipalSyntax A (totientT q)))

private theorem test_formula (q A : PTm n) : (formula nonprincipalTest).subst ![q,A] = hasNonprincipal q A := by
  simp only [nonprincipalTest,hasNonprincipal,← formula_subst,BFm.subst,nonprincipalSyntax,BFm.lt,BFm.le,
    subst_rawDigit,subst_totientT,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,
    Syn.subst_var,Syn.up_zero,subst_up_shift',Matrix.cons_val_zero,Matrix.cons_val_one]

/-- Recover the original retained ordinal, or its principal successor
slot when all unit digits equal one. -/
def ordinalOf (q A : PTm n) : PTm n := sel (bit nonprincipalTest ![q,A]) (indexOfRaw q A) (count q)

private theorem nonprincipal_intro (q A r : PTm n) (hr : Γ ⊢[PRAAx] lt r q)
    (h : Γ ⊢[PRAAx] lt one (rawDigit A (totientT q) r)) : Γ ⊢[PRAAx] hasNonprincipal q A := by
  refine .exI r ?_
  simpa only [nonprincipalSyntax,formula,BFm.lt,BFm.le,Fm.subst_and,subst_lt,Fm.subst_eq,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_rawDigit,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,lt,le] using Prf.andI hr h

private theorem valid_of_nonprincipal (q A : PTm n) (h : Γ ⊢[PRAAx] laws q A)
    (np : Γ ⊢[PRAAx] hasNonprincipal q A) : Γ ⊢[PRAAx] formula (validitySyntax A q (totientT q)) :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂ np))

private theorem digit_congr (q r : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] rawDigit A (totientT q) r ≐ rawDigit B (totientT q) r := by
  ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
    with [h,.eqRefl (totientT q),.eqRefl r] using [subst_rawDigit]

private theorem principal_like_digit (q A r : PTm n) (h : Γ ⊢[PRAAx] laws q A) (hr : Γ ⊢[PRAAx] lt r q)
    (hn : Γ ⊢[PRAAx] neg (hasNonprincipal q A)) :
    Γ ⊢[PRAAx] rawDigit A (totientT q) r ≐ eqb (gcd r q) one := by
  let a := rawDigit A (totientT q) r
  have supported := support_at q A r h hr
  refine .orE (Common.eqb_zero_or_one (gcd r q) one) ?_ ?_
  · exact (zero_of_zero_bit (supported.wk.eqTrans Prf.hyp0)).eqTrans (Prf.eqSymm Prf.hyp0)
  · let Δ := (eqb (gcd r q) one ≐ one) :: Γ
    have oneBit : Δ ⊢[PRAAx] eqb (gcd r q) one ≐ one := Prf.hyp0
    have bitA := supported.wk.eqTrans oneBit
    have ha : Δ ⊢[PRAAx] le one a := by
      change Δ ⊢[PRAAx] lt zero a
      refine LeanProofs.IPRA.Order.lt_of_le_of_ne (zero_le a) (.impI ?_)
      have hz : ((zero : PTm n) ≐ a) :: Δ ⊢[PRAAx] nonzeroT a ≐ zero := zero_bit (Prf.eqSymm Prf.hyp0)
      exact succ_ne_zero (bitA.wk.eqSymm.eqTrans hz)
    have hb : Δ ⊢[PRAAx] le a one := by
      refine .orE (lt_or_le one a) ?_ Prf.hyp0
      exact .botE _ (.impE hn.wk.wk (nonprincipal_intro q A r hr.wk.wk Prf.hyp0))
    exact (le_antisymm hb ha).eqTrans oneBit.eqSymm

/-- Any bounded raw code obeying the common laws has a live ordinal
with exactly the same digit at each residue. -/
theorem ordinal_of_at (q A r : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hb : Γ ⊢[PRAAx] lt A (rawBound q (totientT q))) (h : Γ ⊢[PRAAx] laws q A)
    (hr : Γ ⊢[PRAAx] lt r q) :
    let o := ordinalOf q A
    Γ ⊢[PRAAx] lt o (succ (count q)) ⋏
      (rawDigit (augmentedRaw q o) (totientT q) r ≐ rawDigit A (totientT q) r) := by
  let B := bit nonprincipalTest ![q,A]
  let o := ordinalOf q A
  have yes : Γ ⊢[PRAAx] Fm.iff (B ≐ one) (hasNonprincipal q A) := by
    simpa only [B,test_formula] using bounded_reflection (Γ := Γ) nonprincipalTest ![q,A]
  have no : Γ ⊢[PRAAx] Fm.iff (B ≐ zero) (neg (hasNonprincipal q A)) := by
    simpa only [B,test_formula] using bit_zero_iff (Γ := Γ) nonprincipalTest ![q,A]
  refine .orE (bit_cases nonprincipalTest ![q,A]) ?_ ?_
  · have re : (B ≐ zero) :: Γ ⊢[PRAAx] o ≐ count q := sel_zero Prf.hyp0
    have first := lt_congr re.eqSymm (.eqRefl _) (Common.lt_succ_of_le (le_refl _))
    have last := (digit_congr q r (augmented_principal q o re)).eqTrans
      ((principal_digit q r (Common.pos_of_two_le hq.wk) hr.wk).eqTrans
        (principal_like_digit q A r h.wk hr.wk (no.wk.iffMp Prf.hyp0)).eqSymm)
    exact .andI first last
  · have re : (B ≐ one) :: Γ ⊢[PRAAx] o ≐ indexOfRaw q A := sel_one Prf.hyp0
    have keep := (retention_reflects q A).iffMpr (valid_of_nonprincipal q A h.wk (yes.wk.iffMp Prf.hyp0))
    have found := indexOfRaw_lookup q A hb.wk keep
    have live := lt_congr re.eqSymm (.eqRefl (count q)) found.andE₁
    have rr : (B ≐ one) :: Γ ⊢[PRAAx] rawAt q o ≐ rawAt q (indexOfRaw q A) := by
      ipra_congr (rawAt (var 0) (var 1) : PTm 2) with [.eqRefl q,re] using [subst_rawAt]
    exact .andI (Common.lt_succ_of_le (le_of_lt live))
      (digit_congr q r ((augmented_retained q o live).eqTrans (rr.eqTrans found.andE₂)))

/-- Right multiplication by an original augmented row, with the product
placed back in the same augmented ordinal interval. -/
def translate (q a b : PTm n) : PTm n := ordinalOf q (rawProduct q (augmentedRaw q a) (augmentedRaw q b))

theorem translate_at (q a b r : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] lt a (succ (count q))) (hb : Γ ⊢[PRAAx] lt b (succ (count q)))
    (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] lt (translate q a b) (succ (count q)) ⋏
      (rawDigit (augmentedRaw q (translate q a b)) (totientT q) r ≐ digitMulT (totientT q)
        (rawDigit (augmentedRaw q a) (totientT q) r) (rawDigit (augmentedRaw q b) (totientT q) r)) := by
  let A := augmentedRaw q a
  let B := augmentedRaw q b
  let pos := Common.pos_of_two_le hq
  have live := ordinal_of_at q (rawProduct q A B) r hq (raw_product_bound q A B pos)
    (raw_product_laws q A B hq (augmented_laws q a hq ha) (augmented_laws q b hq hb)) hr
  exact .andI live.andE₁ (live.andE₂.eqTrans (raw_product_digit q A B r pos hr))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterAugmentedTable
