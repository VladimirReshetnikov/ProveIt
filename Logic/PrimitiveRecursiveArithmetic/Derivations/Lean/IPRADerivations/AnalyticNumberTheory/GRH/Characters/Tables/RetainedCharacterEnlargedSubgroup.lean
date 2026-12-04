import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterCosetExtension
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.AnalyticNumberTheory.Sieve.QuadraticForms.SievePairSum

/-! A primitive-recursive membership body for adjoining a modular
unit to a represented subgroup, with its object-level closure laws. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterEnlargedSubgroup

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (cop_mul cop_rem euler_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (cop_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst formula bounded_reflection)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both rem_mul_right_congr)
open RawExponentTableProgram (totientT)
open RetainedCyclicCharacter (unitPower)
open RetainedCharacterSubgroupReturn (member subst_member member_congr productClosed subst_productClosed
  quotientClosed subst_quotientClosed product_at member_multiples firstReturn subst_firstReturn)
open RetainedCharacterCoset (translate representative index subst_index index_congr index_live_member
  index_at_translate k_le_totient translate_representative)
open RetainedCharacterCosetExtension (translate_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every member is a unit in the canonical residue range. -/
def unitSupported (f : PTm 2) (q H : PTm n) : Fm PTm n :=
  .all (member f (Syn.shift H) (var 0) ⟶
    (lt (var 0) (Syn.shift q) ⋏ gcd (var 0) (Syn.shift q) ≐ one))

theorem subst_unitSupported {m : ℕ} (σ : Fin n → PTm m) (f : PTm 2) (q H : PTm n) :
    (unitSupported f q H).subst σ = unitSupported f (Syn.subst σ q) (Syn.subst σ H) := by
  have h : (fun i : Fin n => Syn.up σ i.succ) = (fun i => Syn.shift (σ i)) := rfl
  simp only [unitSupported,Fm.subst_all,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,subst_member,subst_lt,subst_gcd',
    Syn.subst_var,Syn.up_zero,Syn.subst_shift,Syn.shift_subst,h,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

theorem unit_supported_at (f : PTm 2) (q H a : PTm n)
    (hs : Γ ⊢[PRAAx] unitSupported f q H) (ha : Γ ⊢[PRAAx] member f H a) :
    Γ ⊢[PRAAx] lt a q ⋏ gcd a q ≐ one := by
  have rule : Γ ⊢[PRAAx] member f H a ⟶ (lt a q ⋏ gcd a q ≐ one) := by
    ipra_simpa_inst [unitSupported,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,subst_member,subst_lt,subst_gcd',
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hs.allE a
  exact .impE rule ha

def accepted (f : PTm 2) (q u H a : PTm n) : Fm PTm n :=
  lt a q ⋏ lt (index f q u H a) (firstReturn f q u H)

ipra_subst accepted [subst_index,subst_firstReturn]

private def acceptanceTest : BFm 4 :=
  .and (.lt (var 0) (var 1)) (.lt (var 2) (var 3))

def enlargedBit (f : PTm 2) (q u H a : PTm n) : PTm n :=
  bit acceptanceTest ![a,q,index f q u H a,firstReturn f q u H]

theorem subst_enlargedBit {m : ℕ} (σ : Fin n → PTm m) (f : PTm 2) (q u H a : PTm n) :
    Syn.subst σ (enlargedBit f q u H a) =
      enlargedBit f (Syn.subst σ q) (Syn.subst σ u) (Syn.subst σ H) (Syn.subst σ a) := by
  simp only [enlargedBit,bit_subst]
  congr 1
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact subst_index σ f q u H a
  · exact subst_firstReturn σ f q u H

theorem enlarged_bit_iff (f : PTm 2) (q u H a : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (enlargedBit f q u H a ≐ one) (accepted f q u H a) := by
  simpa only [enlargedBit,accepted,acceptanceTest,formula,BFm.lt,BFm.le,Fm.subst_and,Fm.subst_eq,
    PTm.subst_monus,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,lt,le] using
    bounded_reflection (Γ := Γ) acceptanceTest ![a,q,index f q u H a,firstReturn f q u H]

/-- The data and the membership body fit the same subgroup interface
as the original table. -/
def enlargedData (q u H : PTm n) : PTm n := pairT (pairT q u) H

ipra_subst enlargedData [subst_pairT]

def enlargedBody (f : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  enlargedBit f (fstT p) (sndT p) (sndT (var 1)) (var 0)

theorem enlarged_body_at (f : PTm 2) (q u H a : PTm n) :
    Γ ⊢[PRAAx] inst2 (enlargedBody f) a (enlargedData q u H) ≐ enlargedBit f q u H a := by
  let p := fstT (enlargedData q u H)
  have pairRead : Γ ⊢[PRAAx] p ≐ pairT q u := fst_pair _ _
  have qRead : Γ ⊢[PRAAx] fstT p ≐ q := (congrFst pairRead).eqTrans (fst_pair _ _)
  have uRead : Γ ⊢[PRAAx] sndT p ≐ u := (congrSnd pairRead).eqTrans (snd_pair _ _)
  have HRead : Γ ⊢[PRAAx] sndT (enlargedData q u H) ≐ H := snd_pair _ _
  simp only [enlargedBody,inst2,subst_enlargedBit,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (enlargedBit f (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [qRead,uRead,HRead,.eqRefl a] using [subst_enlargedBit]

theorem enlarged_member_iff (f : PTm 2) (q u H a : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (member (enlargedBody f) (enlargedData q u H) a) (accepted f q u H a) := by
  have read := enlarged_body_at (Γ := Γ) f q u H a
  have iff := enlarged_bit_iff (Γ := Γ) f q u H a
  exact .iffI (.impI (iff.wk.iffMp (read.eqSymm.wk.eqTrans Prf.hyp0)))
    (.impI (read.wk.eqTrans (iff.wk.iffMpr Prf.hyp0)))

private theorem accepted_congr (f : PTm 2) (q u H : PTm n) {a b : PTm n}
    (e : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] accepted f q u H a) :
    Γ ⊢[PRAAx] accepted f q u H b :=
  .andI (lt_congr e (.eqRefl _) h.andE₁)
    (lt_congr (index_congr f q u H e) (.eqRefl _) h.andE₂)

theorem translate_accepted (f : PTm 2) (q u H a j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hid : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (ha : Γ ⊢[PRAAx] member f H a) :
    Γ ⊢[PRAAx] accepted f q u H (translate q u a j) := by
  have e := (index_at_translate f q u H a j hq hu hid hp hc ha).andE₁
  exact .andI (rem_lt' hq (a*unitPower q u j))
    (lt_congr e.eqSymm (.eqRefl _) (rem_lt' (Common.succ_pos _) j))

theorem accepted_reconstruct (f : PTm 2) (q u H a : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hid : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (ha : Γ ⊢[PRAAx] accepted f q u H a) :
    let j := index f q u H a
    let b := representative q u a j
    Γ ⊢[PRAAx] member f H b ⋏ (translate q u b j ≐ a) :=
  .andI (index_live_member f q u H a ha.andE₂)
    ((translate_representative q u a _ hq hu
      (le_trans (le_of_lt ha.andE₂) (k_le_totient f q u H hq hu hid hp hc))).eqTrans (rem_small hq ha.andE₁))

theorem accepted_product (f : PTm 2) (q u H a b : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hid : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (ha : Γ ⊢[PRAAx] accepted f q u H a) (hb : Γ ⊢[PRAAx] accepted f q u H b) :
    Γ ⊢[PRAAx] accepted f q u H (rem (a*b) q) := by
  let i := index f q u H a
  let j := index f q u H b
  let x := representative q u a i
  let y := representative q u b j
  have ax := accepted_reconstruct f q u H a hq hu hid hp hc ha
  have by' := accepted_reconstruct f q u H b hq hu hid hp hc hb
  have equality : Γ ⊢[PRAAx] translate q u (rem (x*y) q) (i+j) ≐ rem (a*b) q :=
    (translate_product q u x y i j hq).eqSymm.eqTrans
      (congrAp2 remF (congrMul ax.andE₂ by'.andE₂) (.eqRefl q))
  exact accepted_congr f q u H equality
    (translate_accepted f q u H (rem (x*y) q) (i+j) hq hu hid hp hc
      (product_at f q H x y hp ax.andE₁ by'.andE₁))

theorem accepted_unit (f : PTm 2) (q u H a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hid : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (hs : Γ ⊢[PRAAx] unitSupported f q H) (ha : Γ ⊢[PRAAx] accepted f q u H a) :
    Γ ⊢[PRAAx] lt a q ⋏ gcd a q ≐ one := by
  let i := index f q u H a
  let x := representative q u a i
  have ax := accepted_reconstruct f q u H a (Common.pos_of_two_le hq) hu hid hp hc ha
  have ux := (unit_supported_at f q H x hs ax.andE₁).andE₂
  have ui := cop_rem hq (cop_pw hq hu i)
  exact .andI ha.andE₁ ((congrGcd ax.andE₂.eqSymm (.eqRefl q)).eqTrans (cop_rem hq (cop_mul hq ux ui)))

private theorem translate_zero (q u a : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] translate q u a zero ≐ rem a q :=
  (rem_mul_congr_both hq (.eqRefl (rem a q))
    ((Division.rem_idempotent (x := pw u zero) hq).eqTrans (congrAp2 remF (pw_zero u) (.eqRefl q)))).eqTrans
    (congrAp2 remF (Common.mul_one_right a) (.eqRefl q))

theorem accepts_old_member (f : PTm 2) (q u H a : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hid : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (ha : Γ ⊢[PRAAx] member f H a) (hla : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] accepted f q u H a :=
  accepted_congr f q u H ((translate_zero q u a hq).eqTrans (rem_small hq hla))
    (translate_accepted f q u H a zero hq hu hid hp hc ha)

theorem accepts_generator (f : PTm 2) (q u H : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hid : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H) :
    Γ ⊢[PRAAx] accepted f q u H (rem u q) := by
  have e : Γ ⊢[PRAAx] translate q u (rem one q) one ≐ rem u q :=
    (rem_mul_congr_both hq (Division.rem_idempotent (x := one) hq)
      ((Division.rem_idempotent (x := pw u one) hq).eqTrans (congrAp2 remF (pw_one u) (.eqRefl q)))).eqTrans
      (congrAp2 remF (one_mul u) (.eqRefl q))
  exact accepted_congr f q u H e (translate_accepted f q u H (rem one q) one hq hu hid hp hc hid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterEnlargedSubgroup
