import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterSubgroupReturn

/-! The exponent on a first-return residue acquires a canonical root
from the old subgroup character law in the original totient modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupLift

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (euler_at)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open RawExponentTableProgram (totientT subst_totientT)
open RetainedCyclicCharacter (unitPower subst_unitPower lift_exponent)
open RetainedCharacterSubgroupReturn (member subst_member productClosed subst_productClosed quotientClosed
  member_multiples power_add firstReturn first_return_member first_return_divides_totient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def additionWith (f t : PTm 2) (q H W a : PTm n) : Fm PTm n :=
  .all ((member f (Syn.shift H) (Syn.shift a) ⋏ member f (Syn.shift H) (var 0)) ⟶
    inst2 t (rem (Syn.shift a*var 0) (Syn.shift q)) (Syn.shift W) ≐
      rem (inst2 t (Syn.shift a) (Syn.shift W)+inst2 t (var 0) (Syn.shift W)) (totientT (Syn.shift q)))

ipra_subst additionWith [subst_member,subst_inst2,subst_totientT,rem,Syn.subst_shift,Syn.shift_subst]

/-- The exponent assignment on represented subgroup members takes
multiplication to addition modulo the original totient. -/
def exponentLaw (f t : PTm 2) (q H W : PTm n) : Fm PTm n :=
  .all (additionWith f t (Syn.shift q) (Syn.shift H) (Syn.shift W) (var 0))

ipra_subst exponentLaw [subst_additionWith,Syn.subst_shift,Syn.shift_subst]

theorem exponent_at_product (f t : PTm 2) (q H W a b : PTm n)
    (h : Γ ⊢[PRAAx] exponentLaw f t q H W)
    (ha : Γ ⊢[PRAAx] member f H a) (hb : Γ ⊢[PRAAx] member f H b) :
    Γ ⊢[PRAAx] inst2 t (rem (a*b) q) W ≐ rem (inst2 t a W+inst2 t b W) (totientT q) := by
  have row : Γ ⊢[PRAAx] additionWith f t q H W a := by
    ipra_simpa_inst [exponentLaw,subst_additionWith] using h.allE a
  have rule : Γ ⊢[PRAAx] (member f H a ⋏ member f H b) ⟶
      (inst2 t (rem (a*b) q) W ≐ rem (inst2 t a W+inst2 t b W) (totientT q)) := by
    ipra_simpa_inst [additionWith,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,subst_member,
      subst_inst2,subst_totientT,rem,subst_ap2,PTm.subst_mul,PTm.subst_add] using row.allE b
  exact .impE rule (.andI ha hb)

private def multipleLaw (t : PTm 2) (q u W k i : PTm n) : Fm PTm n :=
  inst2 t (unitPower q u (k*i)) W ≐
    rem (i*inst2 t (unitPower q u k) W) (totientT q)

ipra_subst multipleLaw [subst_inst2,subst_unitPower,subst_totientT,rem]

/-- The subgroup character's exponent at powers of a member scales
modulo the same character order. -/
theorem exponent_at_multiples (f t : PTm 2) (q u H W k m : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hk : Γ ⊢[PRAAx] member f H (unitPower q u k))
    (hz : Γ ⊢[PRAAx] inst2 t (rem one q) W ≐ zero) (hl : Γ ⊢[PRAAx] exponentLaw f t q H W) :
    Γ ⊢[PRAAx] multipleLaw t q u W k m := by
  let q' := Syn.shift q
  let u' := Syn.shift u
  let H' := Syn.shift H
  let W' := Syn.shift W
  let k' := Syn.shift k
  have hq' := Common.pos_shift hq
  have hi' : Γ.map Fm.shift ⊢[PRAAx] member f H' (rem one q') := by
    simpa only [Syn.shift,Fm.shift,H',q',subst_member,rem,subst_ap2,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hi.shift
  have hp' : Γ.map Fm.shift ⊢[PRAAx] productClosed f q' H' := by
    simpa only [Syn.shift,Fm.shift,q',H',subst_productClosed] using hp.shift
  have hk' : Γ.map Fm.shift ⊢[PRAAx] member f H' (unitPower q' u' k') := by
    simpa only [Syn.shift,Fm.shift,q',u',H',k',subst_member,subst_unitPower] using hk.shift
  have hl' : Γ.map Fm.shift ⊢[PRAAx] exponentLaw f t q' H' W' := by
    simpa only [Syn.shift,Fm.shift,q',H',W',subst_exponentLaw] using hl.shift
  have all : Γ ⊢[PRAAx] .all (multipleLaw t q' u' W' k' (var 0)) := by
    ipra_qfind (trivial) [subst_multipleLaw]
    · have e : Γ ⊢[PRAAx] unitPower q u (k*zero) ≐ rem one q :=
        congrAp2 remF ((congrAp2 powF (mul_zero k) (.eqRefl u)).eqTrans (pw_zero u)) (.eqRefl q)
      have start : Γ ⊢[PRAAx] multipleLaw t q u W k zero :=
        ((congrInst2 t e (.eqRefl W)).eqTrans hz).eqTrans
          (((congrAp2 remF (zero_mul _) (.eqRefl _)).eqTrans (rem_zero _)).eqSymm)
      simpa only [q',u',W',k',Syn.subst_inst_shift] using start
    · let i : PTm (n+1) := var 0
      let a := unitPower q' u' (k'*i)
      let b := unitPower q' u' k'
      let h := totientT q'
      let e := inst2 t b W'
      let Δ := multipleLaw t q' u' W' k' i :: Γ.map Fm.shift
      have stepR : Δ ⊢[PRAAx] unitPower q' u' (k'*succ i) ≐ rem (a*b) q' :=
        (congrAp2 remF (congrAp2 powF (mul_succ k' i) (.eqRefl u')) (.eqRefl q')).eqTrans
          (power_add q' u' (k'*i) k' hq'.wk)
      have ha : Δ ⊢[PRAAx] member f H' a :=
        member_multiples f q' u' H' k' i hq'.wk hi'.wk hp'.wk hk'.wk
      have hmod : Δ ⊢[PRAAx] h ≐ succ (pred h) := phi_pos hq'.wk
      have ih : Δ ⊢[PRAAx] inst2 t a W' ≐ rem (i*e) h := Prf.hyp0
      have ihRem := (congrAp2 remF ih (.eqRefl h)).eqTrans (Division.rem_idempotent (x := i*e) hmod)
      have next : Δ ⊢[PRAAx] multipleLaw t q' u' W' k' (succ i) :=
        (congrInst2 t stepR (.eqRefl W')).eqTrans
          ((exponent_at_product f t q' H' W' a b hl'.wk ha hk'.wk).eqTrans
            ((rem_add_congr hmod ihRem (.eqRefl (rem e h))).eqTrans
              (congrAp2 remF (succ_mul i e).eqSymm (.eqRefl h))))
      simpa only [q',u',W',k',i,subst_repl_shift] using next
  simpa only [q',u',W',k',subst_multipleLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE m

/-- The quotient of the old exponent by the first positive return is
the required canonical lift for the adjoining generator. -/
theorem first_return_exponent_lift (f t : PTm 2) (q u H W : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hi : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (hz : Γ ⊢[PRAAx] inst2 t (rem one q) W ≐ zero) (hl : Γ ⊢[PRAAx] exponentLaw f t q H W) :
    let k := firstReturn f q u H
    let e := inst2 t (unitPower q u k) W
    (Γ ⊢[PRAAx] lt e (totientT q)) →
      (Γ ⊢[PRAAx] lt (quo e k) (quo (totientT q) k) ⋏ (k*quo e k ≐ e)) := by
  intro k e bound
  let h := totientT q
  let s := quo h k
  have kpos : Γ ⊢[PRAAx] k ≐ succ (pred k) := Common.succ_pos _
  have divides := first_return_divides_totient f q u H hq hu hi hp hc
  have split : Γ ⊢[PRAAx] h ≐ k*s := eq_of_dvd' kpos divides
  have closed : Γ ⊢[PRAAx] unitPower q u (k*s) ≐ rem one q :=
    (congrAp2 remF (congrAp2 powF split.eqSymm (.eqRefl u)) (.eqRefl q)).eqTrans (euler_at hu hq)
  have computation : Γ ⊢[PRAAx] inst2 t (unitPower q u (k*s)) W ≐ rem (s*e) h :=
    exponent_at_multiples f t q u H W k s hq hi hp (first_return_member f q u H hq hu hi) hz hl
  have killed : Γ ⊢[PRAAx] rem (s*e) h ≐ zero :=
    computation.eqSymm.eqTrans ((congrInst2 t closed (.eqRefl W)).eqTrans hz)
  exact lift_exponent h k e (Common.one_le_of_pos (phi_pos hq))
    (Common.one_le_of_pos kpos) divides bound killed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupLift
