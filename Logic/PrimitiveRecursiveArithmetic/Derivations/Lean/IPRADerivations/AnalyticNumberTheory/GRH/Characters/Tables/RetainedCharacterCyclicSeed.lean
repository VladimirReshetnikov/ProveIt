import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterSubgroupScanCoverage

/-! A concrete guarded table for the cyclic subgroup from which the
separating character is extended. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterCyclicSeed

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt' gcd_rem)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord order_cong)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides (order_dvd_of_pow)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both rem_mul_right_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode sequence_length subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RetainedCyclicCharacter (unitPower)
open RetainedCharacterSubgroupReturn (member firstReturn first_return_member member_power_iff_first_return_dvd)
open RetainedCharacterEnlargedSubgroup (unitSupported accepted_reconstruct enlarged_member_iff translate_accepted)
open RetainedCharacterEnlargementClosure (subgroup)
open RetainedCharacterCoset (translate index representative)
open RetainedCharacterSubgroupScan (tableBody table_body_at table_value_live table_member_range next next_length)
open RetainedCharacterSubgroupCheck (check check_of_subgroup)
open RetainedCharacterSubgroupScanInvariant (next_member_iff next_subgroup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def identityRows : PTm 2 := eqb (var 0) (rem one (var 1))

/-- The finite table of the identity subgroup at the original width. -/
def identityTable (q : PTm n) : PTm n := sequence identityRows q q

ipra_subst identityTable [subst_sequence]

theorem identity_length (q : PTm n) : Γ ⊢[PRAAx] length (identityTable q) ≐ q :=
  sequence_length _ _ _

private theorem identity_row_at (q a : PTm n) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] inst2 tableBody a (identityTable q) ≐ eqb a (rem one q) := by
  rw [table_body_at]
  have read : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.MasterCertificate.entry (identityTable q) a ≐ eqb a (rem one q) := by
    simpa only [identityTable,identityRows,inst2,subst_eqb,rem,subst_ap2,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
      using sequence_decode (x := q) identityRows ha
  exact (table_value_live _ a (lt_congr (.eqRefl _) (identity_length q).eqSymm ha)).eqTrans read

theorem identity_member_iff (q a : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] Fm.iff (member tableBody (identityTable q) a) (a ≐ rem one q) := by
  refine .iffI (.impI ?_) (.impI ?_)
  · let Δ := member tableBody (identityTable q) a :: Γ
    have ha : Δ ⊢[PRAAx] lt a q :=
      lt_congr (.eqRefl a) (identity_length q).wk (table_member_range (identityTable q) a Prf.hyp0)
    exact Common.eq_of_eqb ((identity_row_at q a ha).eqSymm.eqTrans Prf.hyp0)
  · have ha : (a ≐ rem one q) :: Γ ⊢[PRAAx] lt a q :=
      lt_congr Prf.hyp0.eqSymm (.eqRefl _) (rem_lt' hq.wk one)
    exact (identity_row_at q a ha).eqTrans (eqb_of_eq Prf.hyp0)

private theorem identity_mul (q b : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] rem (rem one q * b) q ≐ rem b q :=
  (rem_mul_right_congr b hq (Division.rem_idempotent (x := one) hq)).eqTrans
    (congrAp2 remF (one_mul b) (.eqRefl q))

theorem identity_subgroup (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] subgroup tableBody q (identityTable q) := by
  have hi := (identity_member_iff q (rem one q) hq).iffMpr (.eqRefl _)
  have hs : Γ ⊢[PRAAx] unitSupported tableBody q (identityTable q) := by
    refine .allI (.impI ?_)
    let q' := Syn.shift q
    let a : PTm (n+1) := var 0
    let Δ := member tableBody (identityTable q') a :: Γ.map Fm.shift
    have ha : Δ ⊢[PRAAx] member tableBody (identityTable q') a := Prf.hyp0
    have hq' : Δ ⊢[PRAAx] q' ≐ succ (pred q') := (Common.pos_shift hq).wk
    have eq := (identity_member_iff q' a hq').iffMp ha
    have out : Δ ⊢[PRAAx] lt a q' ⋏ gcd a q' ≐ one :=
      .andI (lt_congr eq.eqSymm (.eqRefl _) (rem_lt' hq' one))
        ((congrGcd eq (.eqRefl q')).eqTrans ((gcd_rem hq' one).eqTrans (LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue.gcd_one_left q')))
    change (member tableBody (Syn.shift (identityTable q)) a :: Γ.map Fm.shift) ⊢[PRAAx]
      lt a q' ⋏ gcd a q' ≐ one
    simpa only [Δ,q',Syn.shift,subst_identityTable] using out
  have hp : Γ ⊢[PRAAx] RetainedCharacterSubgroupReturn.productClosed tableBody q (identityTable q) := by
    refine .allI (.allI (.impI ?_))
    let sh := fun t : PTm n => Syn.shift (Syn.shift t)
    let q' := sh q
    let a : PTm (n+2) := var 1
    let b : PTm (n+2) := var 0
    let T' := identityTable q'
    let Δ := (member tableBody T' a ⋏ member tableBody T' b) :: (Γ.map Fm.shift).map Fm.shift
    have hab : Δ ⊢[PRAAx] member tableBody T' a ⋏ member tableBody T' b := Prf.hyp0
    have hq' : Δ ⊢[PRAAx] q' ≐ succ (pred q') := (Common.pos_shift (Common.pos_shift hq)).wk
    have ea := (identity_member_iff q' a hq').iffMp hab.andE₁
    have eb := (identity_member_iff q' b hq').iffMp hab.andE₂
    have ep := (congrAp2 remF (congrMul ea (.eqRefl b)) (.eqRefl q')).eqTrans (identity_mul q' b hq')
    have out : Δ ⊢[PRAAx] member tableBody T' (rem (a*b) q') :=
      (identity_member_iff q' _ hq').iffMpr
        (ep.eqTrans ((congrAp2 remF eb (.eqRefl q')).eqTrans (Division.rem_idempotent (x := one) hq')))
    change ((member tableBody (sh (identityTable q)) a ⋏ member tableBody (sh (identityTable q)) b) ::
      (Γ.map Fm.shift).map Fm.shift) ⊢[PRAAx] member tableBody (sh (identityTable q)) (rem (a*b) q')
    simpa only [Δ,sh,q',T',Syn.shift,subst_identityTable] using out
  have hc : Γ ⊢[PRAAx] RetainedCharacterSubgroupReturn.quotientClosed tableBody q (identityTable q) := by
    refine .allI (.allI (.impI ?_))
    let sh := fun t : PTm n => Syn.shift (Syn.shift t)
    let q' := sh q
    let a : PTm (n+2) := var 1
    let b : PTm (n+2) := var 0
    let T' := identityTable q'
    let Δ := (lt b q' ⋏ member tableBody T' a ⋏ member tableBody T' (rem (a*b) q')) ::
      (Γ.map Fm.shift).map Fm.shift
    have premise : Δ ⊢[PRAAx] lt b q' ⋏ member tableBody T' a ⋏ member tableBody T' (rem (a*b) q') := Prf.hyp0
    have hq' : Δ ⊢[PRAAx] q' ≐ succ (pred q') := (Common.pos_shift (Common.pos_shift hq)).wk
    have ea := (identity_member_iff q' a hq').iffMp premise.andE₂.andE₁
    have ep := (identity_member_iff q' (rem (a*b) q') hq').iffMp premise.andE₂.andE₂
    have e := (congrAp2 remF (congrMul ea (.eqRefl b)) (.eqRefl q')).eqTrans
      ((identity_mul q' b hq').eqTrans (rem_small hq' premise.andE₁))
    have out : Δ ⊢[PRAAx] member tableBody T' b := (identity_member_iff q' b hq').iffMpr (e.eqSymm.eqTrans ep)
    change ((lt b q' ⋏ member tableBody (sh (identityTable q)) a ⋏
      member tableBody (sh (identityTable q)) (rem (a*b) q')) :: (Γ.map Fm.shift).map Fm.shift)
      ⊢[PRAAx] member tableBody (sh (identityTable q)) b
    simpa only [Δ,sh,q',T',Syn.shift,subst_identityTable] using out
  exact .andI hi (.andI hs (.andI hp hc))

/-- A concrete packed table for the distinguished cyclic subgroup. -/
def cyclicTable (q u : PTm n) : PTm n := next q u (identityTable q)

theorem cyclic_table_check (q u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) : Γ ⊢[PRAAx] check q (cyclicTable q u) ≐ one :=
  check_of_subgroup q (cyclicTable q u) (next_length q u (identityTable q))
    (next_subgroup q u _ hq hu (identity_subgroup q (Common.pos_of_two_le hq)))

private theorem translate_identity (q u i : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] translate q u (rem one q) i ≐ unitPower q u i :=
  (identity_mul q (unitPower q u i) hq).eqTrans (Division.rem_idempotent (x := pw u i) hq)

theorem cyclic_member_power (q u e : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] member tableBody (cyclicTable q u) (unitPower q u e) := by
  let T := identityTable q
  have old := identity_subgroup q hq
  have accepted := translate_accepted tableBody q u T (rem one q) e hq hu
    old.andE₁ old.andE₂.andE₂.andE₁ old.andE₂.andE₂.andE₂ old.andE₁
  exact RetainedCharacterSubgroupReturn.member_congr tableBody (cyclicTable q u) (translate_identity q u e hq)
    ((next_member_iff q u T _).iffMpr ((enlarged_member_iff tableBody q u T _).iffMpr accepted))

/-- Membership in the concrete seed reads back a generator power. -/
theorem cyclic_member_read (q u a : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (ha : Γ ⊢[PRAAx] member tableBody (cyclicTable q u) a) :
    Γ ⊢[PRAAx] unitPower q u (index tableBody q u (identityTable q) a) ≐ a := by
  let T := identityTable q
  let j := index tableBody q u T a
  let b := representative q u a j
  have old := identity_subgroup q hq
  have accepted := (enlarged_member_iff tableBody q u T a).iffMp ((next_member_iff q u T a).iffMp ha)
  have read := accepted_reconstruct tableBody q u T a hq hu old.andE₁ old.andE₂.andE₂.andE₁ old.andE₂.andE₂.andE₂ accepted
  have eb := (identity_member_iff q b hq).iffMp read.andE₁
  exact (translate_identity q u j hq).eqSymm.eqTrans
    ((RetainedCharacterCoset.translate_congr q u eb.eqSymm (.eqRefl j)).eqTrans read.andE₂)

/-- The first return to the concrete identity subgroup is exactly the
ordinary modular order used by the cyclic starter. -/
theorem identity_first_return (q u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] firstReturn tableBody q u (identityTable q) ≐ ord u q := by
  let T := identityTable q
  let k := firstReturn tableBody q u T
  let d := ord u q
  have old := identity_subgroup q hq
  have kpos : Γ ⊢[PRAAx] k ≐ succ (pred k) := Common.succ_pos _
  have dpos : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.succ_pos _
  have sk := first_return_member tableBody q u T hq hu old.andE₁
  have dk := order_dvd_of_pow hu hq ((identity_member_iff q (unitPower q u k) hq).iffMp sk)
  have sd := (identity_member_iff q (unitPower q u d) hq).iffMpr (order_cong hu hq)
  have kd := (member_power_iff_first_return_dvd tableBody q u T d hq hu
    old.andE₁ old.andE₂.andE₂.andE₁ old.andE₂.andE₂.andE₂).iffMp sd
  exact le_antisymm (dvd_le' kpos kd dpos) (dvd_le' dpos dk kpos)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterCyclicSeed
