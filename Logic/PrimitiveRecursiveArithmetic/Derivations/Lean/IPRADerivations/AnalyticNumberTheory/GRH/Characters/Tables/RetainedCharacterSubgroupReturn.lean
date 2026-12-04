import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCyclicCharacter

/-! The first positive return of a modular unit to a finite subgroup
divides the original exponent-table modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupReturn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (euler_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (pred_lt)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open RawExponentTableProgram (totientT)
open RetainedCyclicCharacter (unitPower subst_unitPower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def member (f : PTm 2) (H a : PTm n) : Fm PTm n := inst2 f a H ≐ one

ipra_subst member [subst_inst2]

theorem member_congr (f : PTm 2) (H : PTm n) {a b : PTm n}
    (e : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] member f H a) :
    Γ ⊢[PRAAx] member f H b :=
  (congrInst2 f e (.eqRefl H)).eqSymm.eqTrans h

private def productsWith (f : PTm 2) (q H a : PTm n) : Fm PTm n :=
  .all ((member f (Syn.shift H) (Syn.shift a) ⋏ member f (Syn.shift H) (var 0)) ⟶
    member f (Syn.shift H) (rem (Syn.shift a*var 0) (Syn.shift q)))

private def quotientsWith (f : PTm 2) (q H a : PTm n) : Fm PTm n :=
  .all ((lt (var 0) (Syn.shift q) ⋏ member f (Syn.shift H) (Syn.shift a) ⋏
    member f (Syn.shift H) (rem (Syn.shift a*var 0) (Syn.shift q))) ⟶ member f (Syn.shift H) (var 0))

ipra_subst productsWith [subst_member,rem,Syn.subst_shift,Syn.shift_subst]
ipra_subst quotientsWith [subst_member,rem,Syn.subst_shift,Syn.shift_subst]

/-- Multiplication closure on the represented subgroup. -/
def productClosed (f : PTm 2) (q H : PTm n) : Fm PTm n :=
  .all (productsWith f (Syn.shift q) (Syn.shift H) (var 0))

/-- A residue belongs to the subgroup when its product by a member does. -/
def quotientClosed (f : PTm 2) (q H : PTm n) : Fm PTm n :=
  .all (quotientsWith f (Syn.shift q) (Syn.shift H) (var 0))

ipra_subst productClosed [subst_productsWith,Syn.subst_shift,Syn.shift_subst]
ipra_subst quotientClosed [subst_quotientsWith,Syn.subst_shift,Syn.shift_subst]

theorem product_at (f : PTm 2) (q H a b : PTm n)
    (h : Γ ⊢[PRAAx] productClosed f q H)
    (ha : Γ ⊢[PRAAx] member f H a) (hb : Γ ⊢[PRAAx] member f H b) :
    Γ ⊢[PRAAx] member f H (rem (a*b) q) := by
  have row : Γ ⊢[PRAAx] productsWith f q H a := by
    ipra_simpa_inst [productClosed,subst_productsWith] using h.allE a
  have rule : Γ ⊢[PRAAx] (member f H a ⋏ member f H b) ⟶ member f H (rem (a*b) q) := by
    ipra_simpa_inst [productsWith,Fm.subst_imp,Fm.subst_and,subst_member,rem,subst_ap2,PTm.subst_mul]
      using row.allE b
  exact .impE rule (.andI ha hb)

theorem quotient_at (f : PTm 2) (q H a b : PTm n)
    (h : Γ ⊢[PRAAx] quotientClosed f q H) (hb : Γ ⊢[PRAAx] lt b q)
    (ha : Γ ⊢[PRAAx] member f H a) (hp : Γ ⊢[PRAAx] member f H (rem (a*b) q)) :
    Γ ⊢[PRAAx] member f H b := by
  have row : Γ ⊢[PRAAx] quotientsWith f q H a := by
    ipra_simpa_inst [quotientClosed,subst_quotientsWith] using h.allE a
  have rule : Γ ⊢[PRAAx] (lt b q ⋏ member f H a ⋏ member f H (rem (a*b) q)) ⟶ member f H b := by
    ipra_simpa_inst [quotientsWith,Fm.subst_imp,Fm.subst_and,subst_member,subst_lt,rem,subst_ap2,PTm.subst_mul]
      using row.allE b
  exact .impE rule (.andI hb (.andI ha hp))

theorem power_add (q u a b : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] unitPower q u (a+b) ≐ rem (unitPower q u a * unitPower q u b) q :=
  (congrAp2 remF (pw_add u a b) (.eqRefl q)).eqTrans
    (rem_mul_congr_both hq (Division.rem_idempotent (x := pw u a) hq).eqSymm
      (Division.rem_idempotent (x := pw u b) hq).eqSymm)

theorem member_multiples (f : PTm 2) (q u H k m : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hid : Γ ⊢[PRAAx] member f H (rem one q)) (hprod : Γ ⊢[PRAAx] productClosed f q H)
    (hk : Γ ⊢[PRAAx] member f H (unitPower q u k)) :
    Γ ⊢[PRAAx] member f H (unitPower q u (k*m)) := by
  let q' := Syn.shift q
  let u' := Syn.shift u
  let H' := Syn.shift H
  let k' := Syn.shift k
  have hq' := Common.pos_shift hq
  have hp : Γ.map Fm.shift ⊢[PRAAx] productClosed f q' H' := by
    simpa only [Syn.shift,Fm.shift,q',H',subst_productClosed] using hprod.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] member f H' (unitPower q' u' k') := by
    simpa only [Syn.shift,Fm.shift,q',u',H',k',subst_member,subst_unitPower] using hk.shift
  have all : Γ ⊢[PRAAx] .all (member f H' (unitPower q' u' (k'*var 0))) := by
    ipra_qfind (trivial) [subst_member,subst_unitPower]
    · have e : Γ ⊢[PRAAx] unitPower q u (k*zero) ≐ rem one q :=
        congrAp2 remF ((congrAp2 powF (mul_zero k) (.eqRefl u)).eqTrans (pw_zero u)) (.eqRefl q)
      simpa only [q',u',H',k',Syn.subst_inst_shift] using member_congr f H e.eqSymm hid
    · let Δ := member f H' (unitPower q' u' (k'*var 0)) :: Γ.map Fm.shift
      have e : Δ ⊢[PRAAx] unitPower q' u' (k'*succ (var 0)) ≐
          rem (unitPower q' u' (k'*var 0)*unitPower q' u' k') q' :=
        (congrAp2 remF (congrAp2 powF (mul_succ k' (var 0)) (.eqRefl u')) (.eqRefl q')).eqTrans
          (power_add q' u' (k'*var 0) k' hq'.wk)
      simpa only [q',u',H',k',subst_repl_shift] using
        member_congr f H' e.eqSymm (product_at f q' H' _ _ hp.wk Prf.hyp0 hs.wk)
  simpa only [q',u',H',k',subst_member,subst_unitPower,PTm.subst_mul,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift] using all.allE m

private def returnData (q u H : PTm n) : PTm n := pairT (pairT q u) H

private def returnBody (f : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  monus one (eqb (inst2 f (unitPower (fstT x) (sndT x) (succ (var 0))) (sndT (var 1))) one)

/-- The index before the first positive return into the supplied subgroup. -/
private def returnIndex (f : PTm 2) (q u H : PTm n) : PTm n :=
  Search.mu (returnBody f) (totientT q) (returnData q u H)

def firstReturn (f : PTm 2) (q u H : PTm n) : PTm n := succ (returnIndex f q u H)
ipra_subst firstReturn [returnIndex,Search.mu,subst_ap2,returnData,RawExponentTableProgram.subst_totientT]

private theorem return_body_at (f : PTm 2) (q u H i : PTm n) :
    Γ ⊢[PRAAx] inst2 (returnBody f) i (returnData q u H) ≐
      monus one (eqb (inst2 f (unitPower q u (succ i)) H) one) := by
  let x := fstT (returnData q u H)
  have ex : Γ ⊢[PRAAx] x ≐ pairT q u := fst_pair _ _
  have eq : Γ ⊢[PRAAx] fstT x ≐ q := (congrFst ex).eqTrans (fst_pair _ _)
  have eu : Γ ⊢[PRAAx] sndT x ≐ u := (congrSnd ex).eqTrans (snd_pair _ _)
  have ep : Γ ⊢[PRAAx] unitPower (fstT x) (sndT x) (succ i) ≐ unitPower q u (succ i) := by
    ipra_congr (unitPower (var 0) (var 1) (var 2) : PTm 3)
      with [eq,eu,.eqRefl (succ i)] using [subst_unitPower]
  have ed : Γ ⊢[PRAAx] sndT (returnData q u H) ≐ H := snd_pair _ _
  change Γ ⊢[PRAAx] Syn.subst ![i,returnData q u H] (returnBody f) ≐ _
  simp only [returnBody,subst_inst2,subst_unitPower,subst_fstT,subst_sndT,PTm.subst_monus,subst_eqb,
    ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMonus (.eqRefl _) (Common.congrEqb (congrInst2 f ep ed) (.eqRefl _))

/-- Euler's theorem supplies a witness for the actual bounded search. -/
theorem first_return_member (f : PTm 2) (q u H : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hi : Γ ⊢[PRAAx] member f H (rem one q)) :
    Γ ⊢[PRAAx] member f H (unitPower q u (firstReturn f q u H)) := by
  let h := totientT q
  have hp : Γ ⊢[PRAAx] h ≐ succ (pred h) := phi_pos hq
  have hit : Γ ⊢[PRAAx] member f H (unitPower q u (succ (pred h))) :=
    member_congr f H ((euler_at hu hq).eqSymm.eqTrans
      (congrAp2 remF (congrAp2 powF hp (.eqRefl u)) (.eqRefl q))) hi
  have found := Search.search_found
    ((return_body_at f q u H (pred h)).eqTrans (Common.eqb_compl_zero_of_eq hit)) (pred_lt hp)
  exact Common.eq_of_eqb_compl_zero ((return_body_at f q u H _).eqSymm.eqTrans found.andE₂.andE₁)

private theorem no_small_return (f : PTm 2) (q u H j : PTm n)
    (hj : Γ ⊢[PRAAx] lt (succ j) (firstReturn f q u H))
    (hm : Γ ⊢[PRAAx] member f H (unitPower q u (succ j))) :
    Γ ⊢[PRAAx] Fm.bot :=
  .impE (Search.search_minimal (f := returnBody f) (Order.le_of_lt_succ hj))
    ((return_body_at f q u H j).eqTrans (Common.eqb_compl_zero_of_eq hm))

private theorem return_dvd_of_member (f : PTm 2) (q u H e : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hi : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (he : Γ ⊢[PRAAx] member f H (unitPower q u e)) :
    Γ ⊢[PRAAx] dvd (firstReturn f q u H) e := by
  let k := firstReturn f q u H
  let a := k*quo e k
  let b := rem e k
  have kpos : Γ ⊢[PRAAx] k ≐ succ (pred k) := Common.succ_pos _
  have div := div_mod_at (x := e) kpos
  have core : Γ ⊢[PRAAx] member f H (unitPower q u a) :=
    member_multiples f q u H k (quo e k) hq hi hp (first_return_member f q u H hq hu hi)
  have shifted : Γ ⊢[PRAAx] member f H (rem (unitPower q u a * unitPower q u b) q) :=
    member_congr f H ((congrAp2 remF (congrAp2 powF div.andE₁ (.eqRefl u)) (.eqRefl q)).eqTrans
      (power_add q u a b hq)) he
  have tail : Γ ⊢[PRAAx] member f H (unitPower q u b) :=
    quotient_at f q H _ _ hc (rem_lt' hq (pw u b)) core shifted
  refine .orE (zero_or_succ b) Prf.hyp0 ?_
  exact .botE _ (no_small_return f q u H (pred b)
    (lt_congr Prf.hyp0 (.eqRefl _) div.andE₂.wk)
    (member_congr f H (congrAp2 remF (congrAp2 powF Prf.hyp0 (.eqRefl u)) (.eqRefl q)) tail.wk))

/-- The first positive return divides exactly the exponents that put
the unit back inside the represented subgroup. -/
theorem member_power_iff_first_return_dvd (f : PTm 2) (q u H e : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hi : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H) :
    Γ ⊢[PRAAx] Fm.iff (member f H (unitPower q u e)) (dvd (firstReturn f q u H) e) := by
  refine .iffI (.impI (return_dvd_of_member f q u H e hq.wk hu.wk hi.wk hp.wk hc.wk Prf.hyp0)) (.impI ?_)
  let k := firstReturn f q u H
  have exactMultiplication : (dvd k e) :: Γ ⊢[PRAAx] e ≐ k*quo e k :=
    eq_of_dvd' (Common.succ_pos _) Prf.hyp0
  have hm : (dvd k e) :: Γ ⊢[PRAAx] member f H (unitPower q u (k*quo e k)) :=
    member_multiples f q u H k (quo e k) hq.wk hi.wk hp.wk
    (first_return_member f q u H hq.wk hu.wk hi.wk)
  exact member_congr f H (congrAp2 remF (congrAp2 powF exactMultiplication.eqSymm (.eqRefl u)) (.eqRefl q)) hm

/-- The first positive return therefore divides the original table modulus. -/
theorem first_return_divides_totient (f : PTm 2) (q u H : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hi : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H) :
    Γ ⊢[PRAAx] dvd (firstReturn f q u H) (totientT q) :=
  return_dvd_of_member f q u H (totientT q) hq hu hi hp hc
    (member_congr f H (euler_at hu hq).eqSymm hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupReturn
