import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterEnlargedSubgroup

/-! Subgroup closure for the actual primitive-recursive enlargement. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterEnlargementClosure

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (euler_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both rem_mul_right_congr)
open RawExponentTableProgram (totientT)
open RetainedCyclicCharacter (unitPower)
open RetainedCharacterSubgroupReturn (member subst_member member_congr productClosed subst_productClosed
  quotientClosed subst_quotientClosed product_at member_multiples)
open RetainedCharacterEnlargedSubgroup (unitSupported subst_unitSupported accepted_unit accepts_old_member
  enlargedData subst_enlargedData enlargedBody enlarged_member_iff accepted_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The invariant for a subgroup copied into a character construction. -/
def subgroup (f : PTm 2) (q H : PTm n) : Fm PTm n :=
  member f H (rem one q) ⋏ unitSupported f q H ⋏ productClosed f q H ⋏ quotientClosed f q H

ipra_subst subgroup [subst_member,subst_unitSupported,subst_productClosed,subst_quotientClosed,rem]

theorem enlarged_identity (f : PTm 2) (q u H : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (h : Γ ⊢[PRAAx] subgroup f q H) :
    Γ ⊢[PRAAx] member (enlargedBody f) (enlargedData q u H) (rem one q) :=
  (enlarged_member_iff f q u H (rem one q)).iffMpr
    (accepts_old_member f q u H (rem one q) hq hu h.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂
      h.andE₁ (rem_lt' hq one))

theorem enlarged_unit_at (f : PTm 2) (q u H a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (h : Γ ⊢[PRAAx] subgroup f q H)
    (ha : Γ ⊢[PRAAx] member (enlargedBody f) (enlargedData q u H) a) :
    Γ ⊢[PRAAx] lt a q ⋏ gcd a q ≐ one :=
  accepted_unit f q u H a hq hu h.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂ h.andE₂.andE₁
    ((enlarged_member_iff f q u H a).iffMp ha)

private theorem enlarged_product_at (f : PTm 2) (q u H a b : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (h : Γ ⊢[PRAAx] subgroup f q H)
    (ha : Γ ⊢[PRAAx] member (enlargedBody f) (enlargedData q u H) a)
    (hb : Γ ⊢[PRAAx] member (enlargedBody f) (enlargedData q u H) b) :
    Γ ⊢[PRAAx] member (enlargedBody f) (enlargedData q u H) (rem (a*b) q) :=
  (enlarged_member_iff f q u H _).iffMpr
    (accepted_product f q u H a b hq hu h.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂
      ((enlarged_member_iff f q u H a).iffMp ha) ((enlarged_member_iff f q u H b).iffMp hb))

private theorem subgroup_shift (f : PTm 2) (q H : PTm n) (h : Γ ⊢[PRAAx] subgroup f q H) :
    Γ.map Fm.shift ⊢[PRAAx] subgroup f (Syn.shift q) (Syn.shift H) := by
  simpa only [Fm.shift,Syn.shift,subst_subgroup] using h.shift

private theorem shift_enlargedData (q u H : PTm n) :
    Syn.shift (enlargedData q u H) = enlargedData (Syn.shift q) (Syn.shift u) (Syn.shift H) := by
  simp only [Syn.shift,subst_enlargedData]

private theorem shift_two_le (q : PTm n) (h : Γ ⊢[PRAAx] le two q) :
    Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift q) := by
  simpa only [Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    using Order.shift_le h

theorem enlarged_product_closed (f : PTm 2) (q u H : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (h : Γ ⊢[PRAAx] subgroup f q H) :
    Γ ⊢[PRAAx] productClosed (enlargedBody f) q (enlargedData q u H) := by
  refine .allI (.allI (.impI ?_))
  let sh := fun d : PTm n => Syn.shift (Syn.shift d)
  let a : PTm (n+2) := var 1
  let b : PTm (n+2) := var 0
  let F := enlargedBody f
  let D := enlargedData (sh q) (sh u) (sh H)
  let Ψ := member F D a ⋏ member F D b
  let Δ := Ψ :: (Γ.map Fm.shift).map Fm.shift
  have ha : Δ ⊢[PRAAx] member F D a := (Prf.hyp0 (φ := Ψ)).andE₁
  have hb : Δ ⊢[PRAAx] member F D b := (Prf.hyp0 (φ := Ψ)).andE₂
  have out := enlarged_product_at f (sh q) (sh u) (sh H) a b
    (Common.pos_shift (Common.pos_shift hq)).wk (Gcd.shift_coprime (Gcd.shift_coprime hu)).wk
    (subgroup_shift f _ _ (subgroup_shift f q H h)).wk ha hb
  change ((member F (sh (enlargedData q u H)) a ⋏ member F (sh (enlargedData q u H)) b) ::
      (Γ.map Fm.shift).map Fm.shift) ⊢[PRAAx] member F (sh (enlargedData q u H)) (rem (a*b) (sh q))
  simpa only [sh,shift_enlargedData] using out

private theorem inverse_cancels (q a b : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] gcd a q ≐ one)
    (hb : Γ ⊢[PRAAx] lt b q) :
    Γ ⊢[PRAAx] rem (unitPower q a (pred (totientT q))*rem (a*b) q) q ≐ b := by
  let j := pred (totientT q)
  have inverse : Γ ⊢[PRAAx] rem (pw a j*a) q ≐ rem one q :=
    (congrAp2 remF ((pw_succ a j).eqSymm.eqTrans
      (congrAp2 powF (phi_pos hq).eqSymm (.eqRefl a))) (.eqRefl q)).eqTrans (euler_at ha hq)
  exact (rem_mul_congr_both hq (Division.rem_idempotent (x := pw a j) hq)
    (Division.rem_idempotent (x := a*b) hq)).eqTrans
      ((congrAp2 remF (mul_assoc (pw a j) a b).eqSymm (.eqRefl q)).eqTrans
        ((rem_mul_right_congr b hq inverse).eqTrans
          ((congrAp2 remF (one_mul b) (.eqRefl q)).eqTrans (rem_small hq hb))))

private theorem enlarged_quotient_at (f : PTm 2) (q u H a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (h : Γ ⊢[PRAAx] subgroup f q H)
    (closed : Γ ⊢[PRAAx] productClosed (enlargedBody f) q (enlargedData q u H))
    (hb : Γ ⊢[PRAAx] lt b q)
    (ha : Γ ⊢[PRAAx] member (enlargedBody f) (enlargedData q u H) a)
    (hab : Γ ⊢[PRAAx] member (enlargedBody f) (enlargedData q u H) (rem (a*b) q)) :
    Γ ⊢[PRAAx] member (enlargedBody f) (enlargedData q u H) b := by
  let F := enlargedBody f
  let D := enlargedData q u H
  let j := pred (totientT q)
  have pos := Common.pos_of_two_le hq
  have unit := enlarged_unit_at f q u H a hq hu h ha
  have aPower : Γ ⊢[PRAAx] unitPower q a one ≐ a :=
    (congrAp2 remF (pw_one a) (.eqRefl q)).eqTrans (rem_small pos unit.andE₁)
  have hm := member_multiples F q a D one j pos (enlarged_identity f q u H pos hu h) closed
    (member_congr F D aPower.eqSymm ha)
  have hInv : Γ ⊢[PRAAx] member F D (unitPower q a j) :=
    member_congr F D (congrAp2 remF (congrAp2 powF (one_mul j) (.eqRefl a)) (.eqRefl q)) hm
  exact member_congr F D (inverse_cancels q a b pos unit.andE₂ hb)
    (product_at F q D _ _ closed hInv hab)

theorem enlarged_quotient_closed (f : PTm 2) (q u H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (h : Γ ⊢[PRAAx] subgroup f q H)
    (closed : Γ ⊢[PRAAx] productClosed (enlargedBody f) q (enlargedData q u H)) :
    Γ ⊢[PRAAx] quotientClosed (enlargedBody f) q (enlargedData q u H) := by
  refine .allI (.allI (.impI ?_))
  let sh := fun d : PTm n => Syn.shift (Syn.shift d)
  let a : PTm (n+2) := var 1
  let b : PTm (n+2) := var 0
  let F := enlargedBody f
  let D := enlargedData (sh q) (sh u) (sh H)
  let Ψ := lt b (sh q) ⋏ member F D a ⋏ member F D (rem (a*b) (sh q))
  let Δ := Ψ :: (Γ.map Fm.shift).map Fm.shift
  have premises : Δ ⊢[PRAAx] Ψ := Prf.hyp0
  have closed' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] productClosed F (sh q) D := by
    simpa only [F,sh,D,Fm.shift,Syn.shift,subst_productClosed,subst_enlargedData] using closed.shift.shift
  have out := enlarged_quotient_at f (sh q) (sh u) (sh H) a b
    (shift_two_le _ (shift_two_le q hq)).wk (Gcd.shift_coprime (Gcd.shift_coprime hu)).wk
    (subgroup_shift f _ _ (subgroup_shift f q H h)).wk closed'.wk
    premises.andE₁ premises.andE₂.andE₁ premises.andE₂.andE₂
  change ((lt b (sh q) ⋏ member F (sh (enlargedData q u H)) a ⋏
      member F (sh (enlargedData q u H)) (rem (a*b) (sh q))) ::
      (Γ.map Fm.shift).map Fm.shift) ⊢[PRAAx] member F (sh (enlargedData q u H)) b
  simpa only [sh,shift_enlargedData] using out

theorem enlarged_unit_supported (f : PTm 2) (q u H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (h : Γ ⊢[PRAAx] subgroup f q H) :
    Γ ⊢[PRAAx] unitSupported (enlargedBody f) q (enlargedData q u H) := by
  refine .allI (.impI ?_)
  let sh := fun d : PTm n => Syn.shift d
  let a : PTm (n+1) := var 0
  let F := enlargedBody f
  let D := enlargedData (sh q) (sh u) (sh H)
  let Ψ := member F D a
  let Δ := Ψ :: Γ.map Fm.shift
  have memberA : Δ ⊢[PRAAx] member F D a := Prf.hyp0
  have out := enlarged_unit_at f (sh q) (sh u) (sh H) a
    (shift_two_le q hq).wk (Gcd.shift_coprime hu).wk (subgroup_shift f q H h).wk memberA
  change (member F (sh (enlargedData q u H)) a :: Γ.map Fm.shift) ⊢[PRAAx] lt a (sh q) ⋏ gcd a (sh q) ≐ one
  simpa only [sh,shift_enlargedData] using out

/-- The computed enlarged subgroup satisfies the same invariant as the old one. -/
theorem enlarged_subgroup (f : PTm 2) (q u H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (h : Γ ⊢[PRAAx] subgroup f q H) :
    Γ ⊢[PRAAx] subgroup (enlargedBody f) q (enlargedData q u H) :=
  let qpos := Common.pos_of_two_le hq
  let product := enlarged_product_closed f q u H qpos hu h
  .andI (enlarged_identity f q u H qpos hu h) (.andI (enlarged_unit_supported f q u H hq hu h)
    (.andI product (enlarged_quotient_closed f q u H hq hu h product)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterEnlargementClosure
