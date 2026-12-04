import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterRawProduct

/-! The separately included principal character has a literal radix
code with the same width, order, and verifier laws as retained rows. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPrincipalCode

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open RawExponentTableProgram (rawDigit rawBound totientT subst_totientT)
open RawCharacterVerifier (identitySyntax supportSyntax productSyntax nonzeroT digitMulT)
open ChangedLevelExponentPacketValidity (digitMul_zero_right)
open RetainedCharacterDigitProduct (digit_product_congr digit_product_one digit_product_zero_left zero_bit successor_bit)
open RetainedCharacterRawProduct (laws)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def principalBody : PTm 2 := eqb (gcd (var 0) (var 1)) one

/-- The principal code consists exactly of the original unit indicators. -/
def principalRaw (q : PTm n) : PTm n := packed principalBody q q (succ (totientT q))

ipra_subst principalRaw [subst_packed,subst_totientT]

private theorem principal_body_at (q r : PTm n) : inst2 principalBody r q = eqb (gcd r q) one := by
  simp only [principalBody,inst2,subst_eqb,subst_gcd',PTm.subst_succ,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem principal_bounds (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶
      lt (inst2 principalBody (var 0) (Syn.shift q)) (Syn.shift (succ (totientT q)))) := by
  refine .allI (.impI ?_)
  simp only [principal_body_at,Syn.shift,PTm.subst_succ,subst_totientT]
  have h := (phi_pos (Common.pos_shift hq).wk :
    (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx] totientT (Syn.shift q) ≐ succ (pred (totientT (Syn.shift q))))
  have pos := le_congr (.eqRefl one) h.eqSymm (Common.succ_le_succ (zero_le _))
  exact Common.lt_succ_of_le (le_trans (Common.eqb_le_one _ _) pos)

theorem principal_bound (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] lt (principalRaw q) (rawBound q (totientT q)) :=
  packed_lt _ _ _ _ (principal_bounds q hq)

theorem principal_digit (q r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] rawDigit (principalRaw q) (totientT q) r ≐ eqb (gcd r q) one := by
  simpa only [principal_body_at,rawDigit,principalRaw] using packed_digit principalBody q q (succ (totientT q)) r (principal_bounds q hq) hr

private abbrev digit (q r : PTm n) : PTm n := rawDigit (principalRaw q) (totientT q) r

private theorem principal_support (q r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] nonzeroT (digit q r) ≐ eqb (gcd r q) one := by
  have d := principal_digit q r hq hr
  refine .orE (Common.eqb_zero_or_one (gcd r q) one) ?_ ?_
  · exact (zero_bit (d.wk.eqTrans Prf.hyp0)).eqTrans (Prf.eqSymm Prf.hyp0)
  · exact (successor_bit (d.wk.eqTrans Prf.hyp0)).eqTrans (Prf.eqSymm Prf.hyp0)

private theorem principal_negative_digit (q r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hr : Γ ⊢[PRAAx] lt r q) (hn : Γ ⊢[PRAAx] neg (gcd r q ≐ one)) :
    Γ ⊢[PRAAx] digit q r ≐ zero := (principal_digit q r hq hr).eqTrans (eqb_of_ne hn)

private theorem principal_product (q r s : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hr : Γ ⊢[PRAAx] lt r q) (hs : Γ ⊢[PRAAx] lt s q) :
    Γ ⊢[PRAAx] digit q (rem (r*s) q) ≐ digitMulT (totientT q) (digit q r) (digit q s) := by
  let m := totientT q
  let pos := Common.pos_of_two_le hq
  let v := rem (r*s) q
  have hv := rem_lt' pos (r*s)
  refine .orE (eq_or_ne (gcd s q) one) ?_ ?_
  · let Δ := (gcd s q ≐ one) :: Γ
    have us : Δ ⊢[PRAAx] gcd s q ≐ one := Prf.hyp0
    refine .orE (eq_or_ne (gcd r q) one) ?_ ?_
    · have ur : (gcd r q ≐ one) :: Δ ⊢[PRAAx] gcd r q ≐ one := Prf.hyp0
      have prod := Euler.cop_rem hq.wk.wk (Euler.cop_mul hq.wk.wk ur us.wk)
      have da := (principal_digit q r pos.wk.wk hr.wk.wk).eqTrans (eqb_of_eq ur)
      have db : (gcd r q ≐ one) :: Δ ⊢[PRAAx] digit q s ≐ one := (principal_digit q s pos.wk.wk hs.wk.wk).eqTrans (eqb_of_eq us.wk)
      exact ((principal_digit q v pos.wk.wk hv.wk.wk).eqTrans (eqb_of_eq prod)).eqTrans
        ((digit_product_congr m da db).eqTrans (digit_product_one m)).eqSymm
    · let Θ := neg (gcd r q ≐ one) :: Δ
      have nr : Θ ⊢[PRAAx] neg (gcd r q ≐ one) := Prf.hyp0
      have nv : Θ ⊢[PRAAx] neg (gcd v q ≐ one) := .impI
        (.impE nr.wk (Euler.cop_of_mul hq.wk.wk.wk
          ((congrGcd (mul_comm s r) (.eqRefl q)).eqTrans (Euler.cop_of_rem hq.wk.wk.wk Prf.hyp0))))
      exact (principal_negative_digit q v pos.wk.wk hv.wk.wk nv).eqTrans
        (digit_product_zero_left m (digit q r) (digit q s)
          (zero_bit (principal_negative_digit q r pos.wk.wk hr.wk.wk nr))).eqSymm
  · let Δ := neg (gcd s q ≐ one) :: Γ
    have ns : Δ ⊢[PRAAx] neg (gcd s q ≐ one) := Prf.hyp0
    have nv : Δ ⊢[PRAAx] neg (gcd v q ≐ one) := .impI
      (.impE ns.wk (Euler.cop_of_mul hq.wk.wk (Euler.cop_of_rem hq.wk.wk Prf.hyp0)))
    exact (principal_negative_digit q v pos.wk hv.wk nv).eqTrans
      (digitMul_zero_right m (digit q r) (digit q s)
        (zero_bit (principal_negative_digit q s pos.wk hs.wk ns))).eqSymm

private theorem modulus_shift {q : PTm n} (hq : Γ ⊢[PRAAx] le two q) :
    Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift q) := by
  simpa only [Syn.shift,PTm.subst_succ,PTm.subst_zero] using LeanProofs.IPRA.Order.shift_le hq

theorem principal_laws (q : PTm n) (hq : Γ ⊢[PRAAx] le two q) : Γ ⊢[PRAAx] laws q (principalRaw q) := by
  let A := principalRaw q
  let q' := Syn.shift q
  let pos := Common.pos_of_two_le hq
  have atOne : Γ ⊢[PRAAx] formula (identitySyntax A q (totientT q)) :=
    (principal_digit q (rem one q) pos (rem_lt' pos one)).eqTrans (eqb_of_eq (Euler.cop_rem hq
      (LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue.gcd_one_left q)))
  have support : Γ ⊢[PRAAx] formula (.all q (supportSyntax A q (totientT q))) := by
    refine .allI (.impI ?_)
    have out := principal_support q' (var 0) (Common.pos_shift pos).wk Prf.hyp0
    simpa only [formula,supportSyntax,A,q',Syn.shift,subst_principalRaw,subst_totientT,digit] using out
  have mult : Γ ⊢[PRAAx] formula (.all q (.all q' (productSyntax A q (totientT q)))) := by
    refine .allI (.impI (.allI (.impI ?_)))
    let q'' := Syn.shift q'
    let r : PTm (n+2) := var 1
    let s : PTm (n+2) := var 0
    let L := lt (var 0) q'
    let Δ := lt s q'' :: (L :: Γ.map Fm.shift).map Fm.shift
    have hr : Δ ⊢[PRAAx] lt r q'' := (LeanProofs.IPRA.Order.shift_lt
      (show (L :: Γ.map Fm.shift) ⊢[PRAAx] L from Prf.hyp0)).wk
    have hs : Δ ⊢[PRAAx] lt s q'' := Prf.hyp0
    have out := principal_product q'' r s (modulus_shift (modulus_shift hq)).wk.wk hr hs
    simpa only [formula,productSyntax,A,q'',q',Δ,L,r,s,
      Syn.shift,subst_principalRaw,subst_totientT,digit,List.map_cons] using out
  exact .andI atOne (.andI support mult)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPrincipalCode
