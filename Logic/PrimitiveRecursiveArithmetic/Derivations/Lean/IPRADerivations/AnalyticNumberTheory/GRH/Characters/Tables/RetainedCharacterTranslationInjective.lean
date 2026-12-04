import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterAugmentedTable
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterRawExtensionality
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterDigitCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterCycle

/-! Right multiplication in the actual augmented character family is
injective. Both the principal row and all retained ordinals are included. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterTranslationInjective

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_subst)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open GeneratedExponentTables (count subst_count rawAt indexOfRaw indexOfRaw_rawAt)
open RawExponentTableProgram (rawDigit subst_rawDigit totientT)
open RawCharacterVerifier (nonzeroT digitMulT)
open RetainedCharacterCycle (unitIndex unitIndex_spec)
open RetainedCharacterDigitProduct (zero_of_zero_bit)
open RetainedCharacterDigitCancellation (digit_cancel_right)
open RetainedCharacterRawProduct (support_at subst_rawProduct)
open RetainedCharacterRawExtensionality (raw_ext)
open RetainedCharacterPrincipalCode (principalRaw principal_digit)
open RetainedCharacterAugmentedTable (augmentedRaw subst_augmentedRaw augmented_retained augmented_principal
  augmented_laws augmented_bound ordinalOf translate translate_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_ordinalOf {k : ℕ} (σ : Fin n → PTm k) (q A : PTm n) :
    Syn.subst σ (ordinalOf q A) = ordinalOf (Syn.subst σ q) (Syn.subst σ A) := by
  have e : (fun i => Syn.subst σ (![q,A] i)) = ![Syn.subst σ q,Syn.subst σ A] := by
    funext i
    fin_cases i <;> rfl
  simp only [ordinalOf,sel,bit_subst,e,indexOfRaw,rank,subst_ap2,subst_count,PTm.subst_add,
    PTm.subst_mul,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero]

ipra_subst translate [subst_ordinalOf,subst_rawProduct,subst_augmentedRaw]

private theorem digit_congr (q r : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] rawDigit A (totientT q) r ≐ rawDigit B (totientT q) r := by
  ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
    with [h,.eqRefl (totientT q),.eqRefl r] using [subst_rawDigit]

private theorem retained_ne_principal (q a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] lt a (count q)) : Γ ⊢[PRAAx] neg (rawAt q a ≐ principalRaw q) := by
  let u := unitIndex q a
  have d := unitIndex_spec q a ha
  have principal := (principal_digit q u (Common.pos_of_two_le hq) d.andE₁).eqTrans (eqb_of_eq d.andE₂.andE₂)
  refine .impI ?_
  have e : (rawAt q a ≐ principalRaw q) :: Γ ⊢[PRAAx] rawDigit (rawAt q a) (totientT q) u ≐ one := (digit_congr q u Prf.hyp0).eqTrans principal.wk
  exact lt_irrefl one _ (lt_congr (.eqRefl one) e d.andE₂.andE₁.wk)

private theorem rawAt_injective (q a b : PTm n) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hb : Γ ⊢[PRAAx] lt b (count q)) (e : Γ ⊢[PRAAx] rawAt q a ≐ rawAt q b) : Γ ⊢[PRAAx] a ≐ b := by
  have same : Γ ⊢[PRAAx] indexOfRaw q (rawAt q a) ≐ indexOfRaw q (rawAt q b) := by
    ipra_congr (indexOfRaw (var 0) (var 1) : PTm 2) with [.eqRefl q,e] using [indexOfRaw,rank,subst_ap2]
  exact (indexOfRaw_rawAt q a ha).eqSymm.eqTrans (same.eqTrans (indexOfRaw_rawAt q b hb))

theorem augmented_injective (q a b : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] lt a (succ (count q))) (hb : Γ ⊢[PRAAx] lt b (succ (count q)))
    (e : Γ ⊢[PRAAx] augmentedRaw q a ≐ augmentedRaw q b) : Γ ⊢[PRAAx] a ≐ b := by
  refine .orE (LeanProofs.IPRA.Order.lt_succ_cases ha) ?_ ?_
  · let Δ := lt a (count q) :: Γ
    have la : Δ ⊢[PRAAx] lt a (count q) := Prf.hyp0
    have ar := augmented_retained q a la
    refine .orE (LeanProofs.IPRA.Order.lt_succ_cases (hb.wk (ψ := lt a (count q)))) ?_ ?_
    · exact rawAt_injective q a b la.wk Prf.hyp0
        (ar.wk.eqSymm.eqTrans (e.wk.wk.eqTrans (augmented_retained q b Prf.hyp0)))
    · exact .botE _ (.impE (retained_ne_principal q a hq.wk.wk la.wk)
        (ar.wk.eqSymm.eqTrans (e.wk.wk.eqTrans (augmented_principal q b Prf.hyp0))))
  · let Δ := (a ≐ count q) :: Γ
    have ap : Δ ⊢[PRAAx] a ≐ count q := Prf.hyp0
    have ar := augmented_principal q a ap
    refine .orE (LeanProofs.IPRA.Order.lt_succ_cases (hb.wk (ψ := a ≐ count q))) ?_ ?_
    · exact .botE _ (.impE (retained_ne_principal q b hq.wk.wk Prf.hyp0)
        ((augmented_retained q b Prf.hyp0).eqSymm.eqTrans (e.wk.wk.eqSymm.eqTrans ar.wk)))
    · exact ap.wk.eqTrans (Prf.eqSymm Prf.hyp0)

private theorem digit_lt (h A r : PTm n) : Γ ⊢[PRAAx] lt (rawDigit A h r) (succ h) :=
  rem_lt' (Common.pos_of_succ (.eqRefl (succ h))) _

private theorem same_digit (q a b c r : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] lt a (succ (count q))) (hb : Γ ⊢[PRAAx] lt b (succ (count q)))
    (hc : Γ ⊢[PRAAx] lt c (succ (count q))) (hr : Γ ⊢[PRAAx] lt r q)
    (e : Γ ⊢[PRAAx] translate q a c ≐ translate q b c) :
    Γ ⊢[PRAAx] rawDigit (augmentedRaw q a) (totientT q) r ≐ rawDigit (augmentedRaw q b) (totientT q) r := by
  let A := augmentedRaw q a
  let B := augmentedRaw q b
  let C := augmentedRaw q c
  let m := totientT q
  have ar := support_at q A r (augmented_laws q a hq ha) hr
  have br := support_at q B r (augmented_laws q b hq hb) hr
  have cr := support_at q C r (augmented_laws q c hq hc) hr
  have e' : Γ ⊢[PRAAx] augmentedRaw q (translate q a c) ≐ augmentedRaw q (translate q b c) := by
    ipra_congr (augmentedRaw (var 0) (var 1) : PTm 2) with [.eqRefl q,e] using [subst_augmentedRaw]
  have same := (translate_at q a c r hq ha hc hr).andE₂.eqSymm.eqTrans
    ((digit_congr q r e').eqTrans (translate_at q b c r hq hb hc hr).andE₂)
  refine .orE (Common.eqb_zero_or_one (gcd r q) one) ?_ ?_
  · exact (zero_of_zero_bit (ar.wk.eqTrans Prf.hyp0)).eqTrans (zero_of_zero_bit (br.wk.eqTrans Prf.hyp0)).eqSymm
  · exact digit_cancel_right m _ _ _ (phi_pos (Common.pos_of_two_le hq.wk))
      (digit_lt m A r) (digit_lt m B r) (digit_lt m C r) (ar.wk.eqTrans Prf.hyp0) (br.wk.eqTrans Prf.hyp0)
      (cr.wk.eqTrans Prf.hyp0) same.wk

private theorem modulus_shift {q : PTm n} (hq : Γ ⊢[PRAAx] le two q) :
    Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift q) := by
  simpa only [Syn.shift,PTm.subst_succ,PTm.subst_zero] using LeanProofs.IPRA.Order.shift_le hq

private theorem live_shift {q a : PTm n} (ha : Γ ⊢[PRAAx] lt a (succ (count q))) :
    Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift a) (succ (count (Syn.shift q))) := by
  simpa only [Syn.shift,PTm.subst_succ,subst_count] using LeanProofs.IPRA.Order.shift_lt ha

/-- The literal augmented translation by a fixed original row is injective. -/
theorem translate_injective (q a b c : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] lt a (succ (count q))) (hb : Γ ⊢[PRAAx] lt b (succ (count q)))
    (hc : Γ ⊢[PRAAx] lt c (succ (count q))) (e : Γ ⊢[PRAAx] translate q a c ≐ translate q b c) :
    Γ ⊢[PRAAx] a ≐ b := by
  let A := augmentedRaw q a
  let B := augmentedRaw q b
  refine augmented_injective q a b hq ha hb (raw_ext q A B (augmented_bound q a hq ha) (augmented_bound q b hq hb) ?_)
  refine .allI (.impI ?_)
  let q' := Syn.shift q
  let a' := Syn.shift a
  let b' := Syn.shift b
  let c' := Syn.shift c
  let r : PTm (n+1) := var 0
  have e' : Γ.map Fm.shift ⊢[PRAAx] translate q' a' c' ≐ translate q' b' c' := by
    simpa only [q',a',b',c',Fm.shift,Fm.subst_eq,Syn.shift,subst_translate] using e.shift
  have out := same_digit q' a' b' c' r (modulus_shift hq).wk (live_shift ha).wk (live_shift hb).wk
    (live_shift hc).wk Prf.hyp0 e'.wk
  simpa only [A,B,q',a',b',r,Syn.shift,subst_augmentedRaw] using out

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterTranslationInjective
