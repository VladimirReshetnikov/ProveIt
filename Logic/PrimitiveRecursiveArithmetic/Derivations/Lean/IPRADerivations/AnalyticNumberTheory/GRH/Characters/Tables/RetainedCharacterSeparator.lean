import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterSeparatorDigits
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketValidity

/-! The constructive separator passes the original verifier and is
listed at a computed ordinal of the original retained character block. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSeparator

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open RawExponentTableProgram (totientT rawDigit subst_rawDigit subst_totientT)
open RawCharacterVerifier (identitySyntax supportSyntax productSyntax nonprincipalSyntax validitySyntax nonzeroT digitMulT)
open GeneratedExponentTables (block count rawAt indexOfRaw retention_reflects indexOfRaw_lookup)
open ChangedLevelExponentPacketValidity (sourceDigit_read digitMul_units digitMul_zero_right)
open RetainedCharacterSubgroupScan (tableBody)
open RetainedCharacterSubgroupLift (exponent_at_product)
open RetainedCharacterSeparatorDigits (finalSupport finalExponent final_units_iff final_invariant final_separates
  raw subst_raw raw_lt raw_digit_at_unit raw_digit_at_nonunit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev code (q u a : PTm n) : PTm n := rawDigit (raw q u) (totientT q) a

private theorem zero_bit {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ zero) : Γ ⊢[PRAAx] nonzeroT a ≐ zero :=
  (congrMonus (.eqRefl _) (eqb_of_eq h)).eqTrans (monus_self _)

private theorem unit_bit {a e : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ e) : Γ ⊢[PRAAx] nonzeroT a ≐ one :=
  (congrMonus (.eqRefl _) (eqb_of_ne (.impI (succ_ne_zero (h.wk.eqSymm.eqTrans Prf.hyp0))))).eqTrans (monus_zero _)

private theorem support_at (q u a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] nonzeroT (code q u a) ≐ eqb (gcd a q) one := by
  refine .orE (eq_or_ne (gcd a q) one) ?_ ?_
  · exact (unit_bit (raw_digit_at_unit q u a hq.wk hu.wk ha.wk Prf.hyp0)).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
  · exact (zero_bit (raw_digit_at_nonunit q u a hq.wk hu.wk ha.wk Prf.hyp0)).eqTrans (eqb_of_ne Prf.hyp0).eqSymm

private theorem product_of_units (q u a b : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b q)
    (ua : Γ ⊢[PRAAx] gcd a q ≐ one) (ub : Γ ⊢[PRAAx] gcd b q ≐ one) :
    Γ ⊢[PRAAx] code q u (rem (a*b) q) ≐ digitMulT (totientT q) (code q u a) (code q u b) := by
  let W := finalExponent q u
  have aa := raw_digit_at_unit q u a hq hu ha ua
  have bb := raw_digit_at_unit q u b hq hu hb ub
  have mm := raw_digit_at_unit q u (rem (a*b) q) hq hu (rem_lt' (Common.pos_of_two_le hq) (a*b))
    (Euler.cop_rem hq (Euler.cop_mul hq ua ub))
  have law := exponent_at_product tableBody tableBody q (finalSupport q u) W a b
    (final_invariant q u hq hu).andE₂.andE₂ ((final_units_iff q u a hq hu).iffMpr (.andI ha ua))
    ((final_units_iff q u b hq hu).iffMpr (.andI hb ub))
  have decA := (congrMonus aa (.eqRefl one)).eqTrans ((succ_monus_succ _ zero).eqTrans (monus_zero _))
  have decB := (congrMonus bb (.eqRefl one)).eqTrans ((succ_monus_succ _ zero).eqTrans (monus_zero _))
  have tail := (digitMul_units (totientT q) (code q u a) (code q u b) (unit_bit aa) (unit_bit bb)).eqTrans
    (congrSucc (congrAp2 remF (congrAdd decA decB) (.eqRefl _)))
  exact mm.eqTrans ((congrSucc law).eqTrans tail.eqSymm)

private theorem product_at (q u a b : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b q) :
    Γ ⊢[PRAAx] code q u (rem (a*b) q) ≐ digitMulT (totientT q) (code q u a) (code q u b) := by
  let r := rem (a*b) q
  let hr := rem_lt' (Common.pos_of_two_le hq) (a*b)
  refine .orE (eq_or_ne (gcd b q) one) ?_ ?_
  · let Δ := (gcd b q ≐ one) :: Γ
    have ub : Δ ⊢[PRAAx] gcd b q ≐ one := Prf.hyp0
    refine .orE (eq_or_ne (gcd a q) one) ?_ ?_
    · exact product_of_units q u a b hq.wk.wk hu.wk.wk ha.wk.wk hb.wk.wk Prf.hyp0 ub.wk
    · let Θ := neg (gcd a q ≐ one) :: Δ
      have na : Θ ⊢[PRAAx] neg (gcd a q ≐ one) := Prf.hyp0
      have nprod : Θ ⊢[PRAAx] neg (gcd r q ≐ one) := .impI
        (.impE na.wk (Euler.cop_of_mul hq.wk.wk.wk
          ((congrGcd (mul_comm b a) (.eqRefl q)).eqTrans (Euler.cop_of_rem hq.wk.wk.wk Prf.hyp0))))
      have az := zero_bit (raw_digit_at_nonunit q u a hq.wk.wk hu.wk.wk ha.wk.wk na)
      have rz := raw_digit_at_nonunit q u r hq.wk.wk hu.wk.wk hr.wk.wk nprod
      have prod : Θ ⊢[PRAAx] digitMulT (totientT q) (code q u a) (code q u b) ≐ zero :=
        (congrMul ((congrMul az (.eqRefl _)).eqTrans (zero_mul _)) (.eqRefl _)).eqTrans (zero_mul _)
      exact rz.eqTrans prod.eqSymm
  · let Δ := neg (gcd b q ≐ one) :: Γ
    have nb : Δ ⊢[PRAAx] neg (gcd b q ≐ one) := Prf.hyp0
    have nprod : Δ ⊢[PRAAx] neg (gcd r q ≐ one) := .impI
      (.impE nb.wk (Euler.cop_of_mul hq.wk.wk (Euler.cop_of_rem hq.wk.wk Prf.hyp0)))
    have bz := zero_bit (raw_digit_at_nonunit q u b hq.wk hu.wk hb.wk nb)
    have rz := raw_digit_at_nonunit q u r hq.wk hu.wk hr.wk nprod
    exact rz.eqTrans (digitMul_zero_right (totientT q) (code q u a) (code q u b) bz).eqSymm

private theorem modulus_shift {q : PTm n} (hq : Γ ⊢[PRAAx] le two q) :
    Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift q) := by
  simpa only [Syn.shift,PTm.subst_succ,PTm.subst_zero] using LeanProofs.IPRA.Order.shift_le hq

/-- The candidate digit at the distinguished unit represents a
nonidentity character value. -/
theorem distinguished_digit (q u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (hne : Γ ⊢[PRAAx] neg (rem u q ≐ rem one q)) :
    Γ ⊢[PRAAx] lt one (code q u (rem u q)) :=
  lt_congr (.eqRefl _) (raw_digit_at_unit q u (rem u q) hq hu
    (rem_lt' (Common.pos_of_two_le hq) u) (Euler.cop_rem hq hu)).eqSymm
    (Common.succ_le_succ (final_separates q u hq hu hne).andE₁)

/-- The literal raw table meets all four tests in the actual bounded
retained character verifier. -/
theorem raw_valid (q u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (hne : Γ ⊢[PRAAx] neg (rem u q ≐ rem one q)) :
    Γ ⊢[PRAAx] formula (validitySyntax (raw q u) q (totientT q)) := by
  have pos := Common.pos_of_two_le hq
  have hId : Γ ⊢[PRAAx] formula (identitySyntax (raw q u) q (totientT q)) :=
    (raw_digit_at_unit q u (rem one q) hq hu (rem_lt' pos one)
      (Euler.cop_rem hq (LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue.gcd_one_left q))).eqTrans
        (congrSucc (final_invariant q u hq hu).andE₁)
  have hSupport : Γ ⊢[PRAAx] formula (.all q (supportSyntax (raw q u) q (totientT q))) := by
    refine .allI (.impI ?_)
    simp only [formula,supportSyntax,Syn.shift,subst_raw,subst_totientT]
    exact support_at (Syn.shift q) (Syn.shift u) (var 0) (modulus_shift hq).wk (Gcd.shift_coprime hu).wk Prf.hyp0
  have hProduct : Γ ⊢[PRAAx] formula (.all q (.all (Syn.shift q) (productSyntax (raw q u) q (totientT q)))) := by
    refine .allI (.impI (.allI (.impI ?_)))
    let q' := Syn.shift (Syn.shift q)
    let u' := Syn.shift (Syn.shift u)
    let a : PTm (n+2) := var 1
    let b : PTm (n+2) := var 0
    let Δ := lt b q' :: (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift).map Fm.shift
    have ha : Δ ⊢[PRAAx] lt a q' := (LeanProofs.IPRA.Order.shift_lt
      (show (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift q) from Prf.hyp0)).wk
    have hb : Δ ⊢[PRAAx] lt b q' := Prf.hyp0
    have out := product_at q' u' a b (modulus_shift (modulus_shift hq)).wk.wk
      (Gcd.shift_coprime (Gcd.shift_coprime hu)).wk.wk ha hb
    simpa only [formula,productSyntax,Δ,q',u',a,b,Syn.shift,subst_raw,subst_totientT,code,List.map_cons] using out
  have hWitness : Γ ⊢[PRAAx] formula (.ex q (nonprincipalSyntax (raw q u) (totientT q))) := by
    refine .exI (rem u q) ?_
    simpa only [nonprincipalSyntax,formula,BFm.lt,BFm.le,Fm.subst_and,subst_lt,Fm.subst_eq,
      PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_rawDigit,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,lt,le] using
        Prf.andI (rem_lt' pos u) (distinguished_digit q u hq hu hne)
  exact .andI hId (.andI hSupport (.andI hProduct hWitness))

/-- A computed ordinal of an actual retained nonprincipal character
which is nontrivial on the supplied nonidentity unit. -/
def ordinal (q u : PTm n) : PTm n := indexOfRaw q (raw q u)

theorem ordinal_separates (q u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (hne : Γ ⊢[PRAAx] neg (rem u q ≐ rem one q)) :
    Γ ⊢[PRAAx] lt (ordinal q u) (count q) ⋏
      lt one (entry (sndT (entry (block q) (ordinal q u))) (rem u q)) := by
  have keep := (retention_reflects q (raw q u)).iffMpr (raw_valid q u hq hu hne)
  have lookup := indexOfRaw_lookup q (raw q u) (raw_lt q u hq hu) keep
  have hd := sourceDigit_read q (ordinal q u) (rem u q) lookup.andE₁ (rem_lt' (Common.pos_of_two_le hq) u)
  have e : Γ ⊢[PRAAx] rawDigit (rawAt q (ordinal q u)) (totientT q) (rem u q) ≐ code q u (rem u q) := by
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
      with [lookup.andE₂,.eqRefl (totientT q),.eqRefl (rem u q)] using [subst_rawDigit,ordinal,code]
  exact .andI lookup.andE₁ (lt_congr (.eqRefl one) (hd.eqTrans e).eqSymm (distinguished_digit q u hq hu hne))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSeparator
