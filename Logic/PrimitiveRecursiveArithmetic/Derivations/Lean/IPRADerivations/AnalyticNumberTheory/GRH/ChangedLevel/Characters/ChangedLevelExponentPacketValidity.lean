import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketBounds
import IPRADerivations.Foundations.CrtCoprime
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelUnitLift
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelUnitProducts

/-!
# Arithmetic checks on the changed-level character code

The exact decoder exposes the target digit tests directly. The source
tests are those of the actual retained packet at the source index.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelExponentPacketValidity

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula formula_subst BFm)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt' gcd_rem)
open GeneratedExponentTables (block count rawAt retention retention_reflects retained_validity block_entry subst_block subst_count subst_rawAt)
open RawExponentTableProgram (totientT rawDigit rawTable rawTable_entry subst_totientT subst_rawDigit)
open RawCharacterVerifier (validitySyntax identitySyntax supportSyntax productSyntax nonprincipalSyntax
  nonzeroT digitMulT)
open ChangedLevelExponentPacket (liftDigit changedRaw changedIndex liftRaw_table_entry subst_liftRaw)
open ChangedLevelExponentPacketBounds (changedDigits_bounded totient_scale
  changedIndex_lookup_of_dvd changedIndex_digit_of_dvd)
open ChangedLevelUnitLift (liftUnit lift_unit)
open ChangedLevelUnitProducts (unit_rem_product remainder_product_down unit_project)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem nonzero_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] nonzeroT a ≐ nonzeroT b :=
  congrMonus (.eqRefl _) (Common.congrEqb h (.eqRefl _))

private theorem nonzero_zero (a : PTm n) (h : Γ ⊢[PRAAx] a ≐ zero) :
    Γ ⊢[PRAAx] nonzeroT a ≐ zero :=
  (congrMonus (.eqRefl _) (eqb_of_eq h)).eqTrans (monus_self _)

private theorem nonzero_one (a : PTm n) (h : Γ ⊢[PRAAx] lt zero a) :
    Γ ⊢[PRAAx] nonzeroT a ≐ one :=
  (congrMonus (.eqRefl _) (eqb_of_ne (.impI (lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0 h.wk))))).eqTrans
    (monus_zero _)

private theorem subst_nonzeroT {m : ℕ} (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (nonzeroT x) = nonzeroT (Syn.subst σ x) := by
  simp only [nonzeroT,PTm.subst_monus,subst_eqb,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem subst_digitMulT {m : ℕ} (σ : Fin n → PTm m) (h a b : PTm n) :
    Syn.subst σ (digitMulT h a b) = digitMulT (Syn.subst σ h) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [digitMulT,PTm.subst_mul,PTm.subst_add,PTm.subst_monus,subst_ap2,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,subst_nonzeroT]

private def hasNonprincipal (raw q h : PTm n) : Fm PTm n := formula (.ex q (nonprincipalSyntax raw h))

private theorem subst_hasNonprincipal {m : ℕ} (σ : Fin n → PTm m) (raw q h : PTm n) :
    (hasNonprincipal raw q h).subst σ =
      hasNonprincipal (Syn.subst σ raw) (Syn.subst σ q) (Syn.subst σ h) := by
  simp only [hasNonprincipal,← formula_subst,BFm.subst,nonprincipalSyntax,BFm.lt,BFm.le,
    subst_rawDigit,PTm.subst_monus,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,
    Syn.subst_var,Syn.up_zero,subst_up_shift']

private theorem nonprincipal_intro (raw q h r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r q) (ha : Γ ⊢[PRAAx] lt one (rawDigit raw h r)) :
    Γ ⊢[PRAAx] hasNonprincipal raw q h := by
  refine .exI r ?_
  simpa only [nonprincipalSyntax,formula,BFm.lt,BFm.le,Fm.subst_and,subst_lt,Fm.subst_eq,
    PTm.subst_monus,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,subst_rawDigit,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,lt,le] using Prf.andI hr ha

/-- Read the exact unit test at a live residue of a generated packet. -/
theorem source_support_at (q i r : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q))
    (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] nonzeroT (rawDigit (rawAt q i) (totientT q) r) ≐ eqb (gcd r q) one := by
  have hs : Γ ⊢[PRAAx] formula (.all q (supportSyntax (rawAt q i) q (totientT q))) :=
    (retained_validity q i hi).andE₂.andE₁
  have he : Γ ⊢[PRAAx] lt r q ⟶
      nonzeroT (rawDigit (rawAt q i) (totientT q) r) ≐ eqb (gcd r q) one := by
    simpa only [formula,supportSyntax,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_rawDigit,
      subst_nonzeroT,subst_gcd',subst_eqb,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using hs.allE r
  exact .impE he hr

theorem subst_changedRaw {m : ℕ} (σ : Fin n → PTm m) (q Q i : PTm n) :
    Syn.subst σ (changedRaw q Q i) =
      changedRaw (Syn.subst σ q) (Syn.subst σ Q) (Syn.subst σ i) := by
  simp only [changedRaw,subst_liftRaw,subst_sndT,subst_entry,subst_block]

/-- The semantic comparison of the actual source packet field and its raw code is an object equality. -/
theorem sourceDigit_read (q i r : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q))
    (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] entry (sndT (entry (block q) i)) r ≐ rawDigit (rawAt q i) (totientT q) r := by
  have hc : Γ ⊢[PRAAx] sndT (entry (block q) i) ≐ rawTable (rawAt q i) q (totientT q) :=
    (congrSnd (block_entry q i hi)).eqTrans (snd_pair _ _)
  exact (entry_congr hc (.eqRefl r)).eqTrans (rawTable_entry _ _ _ _ hr)

private abbrev scaleDigit (v a : PTm n) : PTm n := succ (monus a one * v)

private theorem digitMul_congr (h : PTm n) {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] digitMulT h a b ≐ digitMulT h a' b' := by
  ipra_congr (digitMulT (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl h,ha,hb] using [subst_digitMulT]

private theorem digitMul_zero_left (h a b : PTm n) (ha : Γ ⊢[PRAAx] nonzeroT a ≐ zero) :
    Γ ⊢[PRAAx] digitMulT h a b ≐ zero :=
  (congrMul ((congrMul ha (.eqRefl _)).eqTrans (zero_mul _)) (.eqRefl _)).eqTrans (zero_mul _)

/-- Evaluate the multiplication check when the second digit vanishes. -/
theorem digitMul_zero_right (h a b : PTm n) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ zero) :
    Γ ⊢[PRAAx] digitMulT h a b ≐ zero :=
  (congrMul ((congrMul (.eqRefl _) hb).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans (zero_mul _)

/-- Evaluate the multiplication check for two nonzero digits. -/
theorem digitMul_units (h a b : PTm n)
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one) :
    Γ ⊢[PRAAx] digitMulT h a b ≐ succ (rem (monus a one + monus b one) h) := by
  have hbits := (congrMul ha hb).eqTrans (one_mul _)
  exact (congrMul hbits (.eqRefl _)).eqTrans
    ((one_mul _).eqTrans ((add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm))

private theorem monus_scaleDigit (v a : PTm n) :
    Γ ⊢[PRAAx] monus (scaleDigit v a) one ≐ monus a one * v :=
  (succ_monus_succ _ _).eqTrans (monus_zero _)

private theorem rem_scale (h H v x : PTm n) (hh : Γ ⊢[PRAAx] h ≐ succ (pred h))
    (hH : Γ ⊢[PRAAx] H ≐ succ (pred H)) (hv : Γ ⊢[PRAAx] le one v)
    (he : Γ ⊢[PRAAx] H ≐ h * v) :
    Γ ⊢[PRAAx] rem (x * v) H ≐ rem x h * v := by
  have hd := div_mod_at (x := x) hh
  have hrem := Order.mul_lt_mul_right hv hd.andE₂
  have hdecomp : Γ ⊢[PRAAx] x * v ≐ H * quo x h + rem x h * v :=
    (congrMul hd.andE₁ (.eqRefl _)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] (h * quo x h + rem x h) * v ≐ (h * v) * quo x h + rem x h * v).eqTrans
        (congrAdd (congrMul he.eqSymm (.eqRefl _)) (.eqRefl _)))
  exact (div_mod_unique_at hH hdecomp (lt_congr (.eqRefl _) he.eqSymm hrem)).andE₂

private theorem digitMul_scale (h H v a b : PTm n)
    (hh : Γ ⊢[PRAAx] h ≐ succ (pred h)) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (hv : Γ ⊢[PRAAx] le one v) (he : Γ ⊢[PRAAx] H ≐ h * v)
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one) :
    Γ ⊢[PRAAx] digitMulT H (scaleDigit v a) (scaleDigit v b) ≐ scaleDigit v (digitMulT h a b) := by
  let x := monus a one + monus b one
  have hg : Γ ⊢[PRAAx] monus (scaleDigit v a) one + monus (scaleDigit v b) one ≐ x * v :=
    (congrAdd (monus_scaleDigit v a) (monus_scaleDigit v b)).eqTrans (add_mul _ _ _).eqSymm
  have left := digitMul_units (Γ := Γ) H (scaleDigit v a) (scaleDigit v b)
    (nonzero_one _ (zero_lt_succ _)) (nonzero_one _ (zero_lt_succ _))
  have hleft := left.eqTrans (congrSucc ((congrAp2 remF hg (.eqRefl _)).eqTrans (rem_scale h H v x hh hH hv he)))
  have hr := (congrMonus (digitMul_units h a b ha hb) (.eqRefl _)).eqTrans
    ((succ_monus_succ _ _).eqTrans (monus_zero _))
  exact hleft.eqTrans (congrSucc (congrMul hr (.eqRefl _))).eqSymm

/-- Read the exact multiplication test at two live residues of a generated packet. -/
theorem source_product_at (q i r s : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q))
    (hr : Γ ⊢[PRAAx] lt r q) (hs : Γ ⊢[PRAAx] lt s q) :
    Γ ⊢[PRAAx] rawDigit (rawAt q i) (totientT q) (rem (r*s) q) ≐
      digitMulT (totientT q) (rawDigit (rawAt q i) (totientT q) r)
        (rawDigit (rawAt q i) (totientT q) s) := by
  have hp : Γ ⊢[PRAAx] formula (.all q (.all (Syn.shift q) (productSyntax (rawAt q i) q (totientT q)))) :=
    (retained_validity q i hi).andE₂.andE₂.andE₁
  have h := hp.allE r
  simp only [formula,productSyntax,Fm.subst_imp,Fm.subst_all,Fm.subst_eq,subst_lt,subst_rawDigit,
    subst_digitMulT,subst_ap2,PTm.subst_mul,Syn.subst_var,Syn.inst_zero,Syn.up_zero,Syn.up_one,
    subst_up_shift',Syn.subst_inst_shift] at h
  have h' := (Prf.impE h hr).allE s
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_rawDigit,subst_digitMulT,subst_ap2,
    PTm.subst_mul,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at h'
  exact .impE h' hs

section PositiveLevels

variable {q Q i : PTm n}
variable (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
variable (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q))

include hq hQ hdiv hi

/-- Exact arithmetic readback of an expanded code at any target residue. -/
theorem changedRaw_digit (r : PTm n) (hr : Γ ⊢[PRAAx] lt r Q) :
    Γ ⊢[PRAAx] rawDigit (changedRaw q Q i) (totientT Q) r ≐ liftDigit (sndT (entry (block q) i)) q Q r :=
  (rawTable_entry _ _ _ _ hr).eqSymm.eqTrans
    (liftRaw_table_entry _ q Q r (changedDigits_bounded q Q i hq hQ hdiv hi) hr)

/-- The target digit on a unit is the scaled and shifted source exponent. -/
theorem changedRaw_digit_unit (r : PTm n) (hr : Γ ⊢[PRAAx] lt r Q)
    (hu : Γ ⊢[PRAAx] eqb (gcd r Q) one ≐ one) :
    Γ ⊢[PRAAx] rawDigit (changedRaw q Q i) (totientT Q) r ≐
      succ (monus (rawDigit (rawAt q i) (totientT q) (rem r q)) one *
        quo (totientT Q) (totientT q)) := by
  have he := sourceDigit_read q i (rem r q) hi (rem_lt' hq r)
  exact (changedRaw_digit hq hQ hdiv hi r hr).eqTrans
    ((congrMul hu (congrSucc (congrMul (congrMonus he (.eqRefl _)) (.eqRefl _)))).eqTrans (one_mul _))

/-- The corresponding target digit vanishes on a nonunit. -/
theorem changedRaw_digit_nonunit (r : PTm n) (hr : Γ ⊢[PRAAx] lt r Q)
    (hu : Γ ⊢[PRAAx] eqb (gcd r Q) one ≐ zero) :
    Γ ⊢[PRAAx] rawDigit (changedRaw q Q i) (totientT Q) r ≐ zero :=
  (changedRaw_digit hq hQ hdiv hi r hr).eqTrans ((congrMul hu (.eqRefl _)).eqTrans (zero_mul _))

/-- The actual lifted raw code passes the arithmetic identity check. -/
theorem changedRaw_identity :
    Γ ⊢[PRAAx] formula (identitySyntax (changedRaw q Q i) Q (totientT Q)) := by
  let r := rem one Q
  have hg : Γ ⊢[PRAAx] gcd one Q ≐ one :=
    Order.gcd_eq_one_of_dvd (Order.gcd_pos_right hQ) (.orI₁ (.eqRefl _))
  have hu := eqb_of_eq ((gcd_rem hQ one).eqTrans hg)
  have hSource : Γ ⊢[PRAAx] rawDigit (rawAt q i) (totientT q) (rem one q) ≐ one :=
    (retained_validity q i hi).andE₁
  have he : Γ ⊢[PRAAx] rawDigit (rawAt q i) (totientT q) (rem r q) ≐ one :=
    (congrAp2 remF (congrAp2 quoF (.eqRefl _) (congrAp2 powF (remdvd hq hQ hdiv) (.eqRefl _)))
      (.eqRefl _)).eqTrans hSource
  exact (changedRaw_digit_unit hq hQ hdiv hi r (rem_lt' hQ one) hu).eqTrans
    (congrSucc ((congrMul ((congrMonus he (.eqRefl _)).eqTrans (monus_self _)) (.eqRefl _)).eqTrans
      (zero_mul _)))

/-- The actual lifted code has the correct unit bit at a live target residue. -/
theorem changedRaw_support_at (r : PTm n) (hr : Γ ⊢[PRAAx] lt r Q) :
    Γ ⊢[PRAAx] nonzeroT (rawDigit (changedRaw q Q i) (totientT Q) r) ≐ eqb (gcd r Q) one := by
  let d := rawDigit (changedRaw q Q i) (totientT Q) r
  refine .orE (Common.eqb_zero_or_one (gcd r Q) one) ?_ ?_
  · have hz := changedRaw_digit_nonunit hq.wk hQ.wk hdiv.wk hi.wk r hr.wk Prf.hyp0
    exact (nonzero_zero d hz).eqTrans (Prf.eqSymm Prf.hyp0)
  · have hu := changedRaw_digit_unit hq.wk hQ.wk hdiv.wk hi.wk r hr.wk Prf.hyp0
    exact ((nonzero_congr hu).eqTrans (nonzero_one _ (zero_lt_succ _))).eqTrans (Prf.eqSymm Prf.hyp0)

/-- The pointwise unit check closes over all live target residues inside iPRA. -/
theorem changedRaw_support :
    Γ ⊢[PRAAx] formula (.all Q (supportSyntax (changedRaw q Q i) Q (totientT Q))) := by
  refine .allI (.impI ?_)
  let L := lt (var 0) (Syn.shift Q)
  have hq' := (Common.pos_shift hq).wk (ψ := L)
  have hQ' := (Common.pos_shift hQ).wk (ψ := L)
  have hd' := (Gcd.shift_dvd hdiv).wk (ψ := L)
  have hi' : L :: Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift i) (count (Syn.shift q)) := by
    simpa only [Syn.shift,subst_count] using (Order.shift_lt hi).wk (ψ := L)
  simpa only [L,formula,supportSyntax,Syn.shift,subst_changedRaw,subst_totientT] using
    changedRaw_support_at hq' hQ' hd' hi' (var 0) Prf.hyp0

private theorem nonprincipal_lift_witness (r : PTm n) (hr : Γ ⊢[PRAAx] lt r q)
    (hn : Γ ⊢[PRAAx] lt one (rawDigit (rawAt q i) (totientT q) r)) :
    Γ ⊢[PRAAx] hasNonprincipal (changedRaw q Q i) Q (totientT Q) := by
  let a := rawDigit (rawAt q i) (totientT q) r
  let v := quo (totientT Q) (totientT q)
  let t := liftUnit r q Q
  have hu := Common.eq_of_eqb ((source_support_at q i r hi hr).eqSymm.eqTrans
    (nonzero_one a (lt_of_le_of_lt (zero_le one) hn)))
  have h := lift_unit hq hQ hdiv hr hu
  have hd := changedRaw_digit_unit hq hQ hdiv hi t h.andE₁ (eqb_of_eq h.andE₂.andE₂)
  have ha : Γ ⊢[PRAAx] rawDigit (rawAt q i) (totientT q) (rem t q) ≐ a :=
    congrAp2 remF (congrAp2 quoF (.eqRefl _) (congrAp2 powF h.andE₂.andE₁ (.eqRefl _))) (.eqRefl _)
  have hb : Γ ⊢[PRAAx] le one (monus a one * v) :=
    le_trans (totient_scale q Q hq hQ hdiv).andE₁
      (le_congr (one_mul v) (.eqRefl _) (mul_le_mul_right v (Common.one_le_monus_of_lt one a hn)))
  have hd' := hd.eqTrans (congrSucc (congrMul (congrMonus ha (.eqRefl _)) (.eqRefl _)))
  exact nonprincipal_intro _ _ _ t h.andE₁
    (lt_congr (.eqRefl one) hd'.eqSymm (Order.succ_le_succ hb))

/-- The source packet's actual nonprincipal witness lifts to a target nonprincipal witness. -/
theorem changedRaw_nonprincipal :
    Γ ⊢[PRAAx] formula (.ex Q (nonprincipalSyntax (changedRaw q Q i) (totientT Q))) := by
  change _ ⊢[PRAAx] hasNonprincipal (changedRaw q Q i) Q (totientT Q)
  have hs : Γ ⊢[PRAAx] hasNonprincipal (rawAt q i) q (totientT q) :=
    (retained_validity q i hi).andE₂.andE₂.andE₂
  refine .exE hs ?_
  let q' := Syn.shift q
  let Q' := Syn.shift Q
  let i' := Syn.shift i
  let A := lt (var 0) q' ⋏ formula (nonprincipalSyntax (rawAt q i) (totientT q))
  have hq' := (Common.pos_shift hq).wk (ψ := A)
  have hQ' := (Common.pos_shift hQ).wk (ψ := A)
  have hd' := (Gcd.shift_dvd hdiv).wk (ψ := A)
  have hi' : A :: Γ.map Fm.shift ⊢[PRAAx] lt i' (count q') := by
    simpa only [q',i',Syn.shift,subst_count] using (Order.shift_lt hi).wk (ψ := A)
  have ht : A :: Γ.map Fm.shift ⊢[PRAAx] lt one (rawDigit (rawAt q' i') (totientT q') (var 0)) := by
    have ht : A :: Γ.map Fm.shift ⊢[PRAAx] formula (nonprincipalSyntax (rawAt q i) (totientT q)) :=
      Prf.hyp0.andE₂
    simpa only [nonprincipalSyntax,formula,BFm.lt,BFm.le,q',i',Syn.shift,subst_rawAt,subst_totientT,lt,le] using ht
  have hc := nonprincipal_lift_witness hq' hQ' hd' hi' (var 0) Prf.hyp0.andE₁ ht
  simpa only [A,q',Q',i',Fm.shift,Syn.shift,subst_hasNonprincipal,subst_changedRaw,subst_totientT] using hc

private theorem changedRaw_product_units (r s : PTm n) (hr : Γ ⊢[PRAAx] lt r Q) (hs : Γ ⊢[PRAAx] lt s Q)
    (hu : Γ ⊢[PRAAx] gcd r Q ≐ one) (hv : Γ ⊢[PRAAx] gcd s Q ≐ one) :
    Γ ⊢[PRAAx] rawDigit (changedRaw q Q i) (totientT Q) (rem (r*s) Q) ≐
      digitMulT (totientT Q) (rawDigit (changedRaw q Q i) (totientT Q) r)
        (rawDigit (changedRaw q Q i) (totientT Q) s) := by
  let h := totientT q
  let H := totientT Q
  let v := quo H h
  let a := rawDigit (rawAt q i) h (rem r q)
  let b := rawDigit (rawAt q i) h (rem s q)
  let c := rawDigit (rawAt q i) h (rem (rem (r*s) Q) q)
  let t := rem (r*s) Q
  let f := rawDigit (changedRaw q Q i) H
  have hu' := unit_project hq hdiv hu
  have hv' := unit_project hq hdiv hv
  have ha : Γ ⊢[PRAAx] nonzeroT a ≐ one :=
    (source_support_at q i (rem r q) hi (rem_lt' hq r)).eqTrans (eqb_of_eq hu')
  have hb : Γ ⊢[PRAAx] nonzeroT b ≐ one :=
    (source_support_at q i (rem s q) hi (rem_lt' hq s)).eqTrans (eqb_of_eq hv')
  have ht := Prf.impE (unit_rem_product r s hQ).andE₂ (Prf.andI hu hv)
  have hmod : Γ ⊢[PRAAx] rem t q ≐ rem (rem r q * rem s q) q :=
    remainder_product_down hq hQ hdiv
  have hc : Γ ⊢[PRAAx] c ≐ digitMulT h a b :=
    (congrAp2 remF (congrAp2 quoF (.eqRefl _) (congrAp2 powF hmod (.eqRefl _))) (.eqRefl _)).eqTrans
      (source_product_at q i (rem r q) (rem s q) hi (rem_lt' hq r) (rem_lt' hq s))
  have hrF : Γ ⊢[PRAAx] f r ≐ scaleDigit v a := changedRaw_digit_unit hq hQ hdiv hi r hr (eqb_of_eq hu)
  have hsF : Γ ⊢[PRAAx] f s ≐ scaleDigit v b := changedRaw_digit_unit hq hQ hdiv hi s hs (eqb_of_eq hv)
  have htF : Γ ⊢[PRAAx] f t ≐ scaleDigit v c :=
    changedRaw_digit_unit hq hQ hdiv hi t (rem_lt' hQ (r*s)) (eqb_of_eq ht)
  have hscale := totient_scale q Q hq hQ hdiv
  have hm := digitMul_scale h H v a b (Order.phi_pos hq) (Order.phi_pos hQ) hscale.andE₁ hscale.andE₂ ha hb
  exact htF.eqTrans ((congrSucc (congrMul (congrMonus hc (.eqRefl _)) (.eqRefl _))).eqTrans
    (hm.eqSymm.eqTrans (digitMul_congr H hrF.eqSymm hsF.eqSymm)))

/-- The actual lifted digits respect multiplication at every pair of live target residues. -/
theorem changedRaw_product_at (r s : PTm n) (hr : Γ ⊢[PRAAx] lt r Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] rawDigit (changedRaw q Q i) (totientT Q) (rem (r*s) Q) ≐
      digitMulT (totientT Q) (rawDigit (changedRaw q Q i) (totientT Q) r)
        (rawDigit (changedRaw q Q i) (totientT Q) s) := by
  let H := totientT Q
  let f := rawDigit (changedRaw q Q i) H
  let t := rem (r*s) Q
  refine .orE (eq_or_ne (gcd r Q) one) ?_ ?_
  · refine .orE (eq_or_ne (gcd s Q) one) ?_ ?_
    · exact changedRaw_product_units hq.wk.wk hQ.wk.wk hdiv.wk.wk hi.wk.wk r s hr.wk.wk hs.wk.wk Prf.hyp1 Prf.hyp0
    · have hz : neg (gcd s Q ≐ one) :: (gcd r Q ≐ one) :: Γ ⊢[PRAAx] neg (gcd t Q ≐ one) := .impI <|
        .impE Prf.hyp1 (Prf.impE (unit_rem_product r s hQ.wk.wk.wk).andE₁ Prf.hyp0).andE₂
      have hz₀ : neg (gcd s Q ≐ one) :: (gcd r Q ≐ one) :: Γ ⊢[PRAAx] f t ≐ zero :=
        changedRaw_digit_nonunit hq.wk.wk hQ.wk.wk hdiv.wk.wk hi.wk.wk t
          (rem_lt' hQ.wk.wk (r*s)) (eqb_of_ne hz)
      have hb : neg (gcd s Q ≐ one) :: (gcd r Q ≐ one) :: Γ ⊢[PRAAx] nonzeroT (f s) ≐ zero :=
        (changedRaw_support_at hq.wk.wk hQ.wk.wk hdiv.wk.wk hi.wk.wk s hs.wk.wk).eqTrans
        (eqb_of_ne Prf.hyp0)
      exact hz₀.eqTrans (digitMul_zero_right H (f r) (f s) hb).eqSymm
  · have hz : neg (gcd r Q ≐ one) :: Γ ⊢[PRAAx] neg (gcd t Q ≐ one) := .impI <|
      .impE Prf.hyp1 (Prf.impE (unit_rem_product r s hQ.wk.wk).andE₁ Prf.hyp0).andE₁
    have hz₀ : neg (gcd r Q ≐ one) :: Γ ⊢[PRAAx] f t ≐ zero :=
      changedRaw_digit_nonunit hq.wk hQ.wk hdiv.wk hi.wk t (rem_lt' hQ.wk (r*s)) (eqb_of_ne hz)
    have ha : neg (gcd r Q ≐ one) :: Γ ⊢[PRAAx] nonzeroT (f r) ≐ zero :=
      (changedRaw_support_at hq.wk hQ.wk hdiv.wk hi.wk r hr.wk).eqTrans (eqb_of_ne Prf.hyp0)
    exact hz₀.eqTrans (digitMul_zero_left H (f r) (f s) ha).eqSymm

/-- The target passes the bounded multiplication scan. -/
theorem changedRaw_product :
    Γ ⊢[PRAAx] formula (.all Q (.all (Syn.shift Q) (productSyntax (changedRaw q Q i) Q (totientT Q)))) := by
  refine .allI (.impI (.allI (.impI ?_)))
  let A := lt (var 0) (Syn.shift Q)
  let B := lt (var 0) (Syn.shift (Syn.shift Q))
  let q' := Syn.shift (Syn.shift q)
  let Q' := Syn.shift (Syn.shift Q)
  let i' := Syn.shift (Syn.shift i)
  have hq' := (Common.pos_shift ((Common.pos_shift hq).wk (ψ := A))).wk (ψ := B)
  have hQ' := (Common.pos_shift ((Common.pos_shift hQ).wk (ψ := A))).wk (ψ := B)
  have hd' := (Gcd.shift_dvd ((Gcd.shift_dvd hdiv).wk (ψ := A))).wk (ψ := B)
  have hi₁ : A :: Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift i) (count (Syn.shift q)) := by
    simpa only [Syn.shift,subst_count] using (Order.shift_lt hi).wk (ψ := A)
  have hi₂ : B :: (A :: Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] lt i' (count q') := by
    simpa only [q',i',Syn.shift,subst_count] using (Order.shift_lt hi₁).wk (ψ := B)
  have hr₁ : A :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift Q) := Prf.hyp0
  have hr₂ : B :: (A :: Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] lt (var 1) Q' := by
    have h₁ : (0 : Fin (n+1)).succ = (1 : Fin (n+2)) := rfl
    simpa only [Q',Syn.shift,Syn.subst_var,h₁] using (Order.shift_lt hr₁).wk (ψ := B)
  have hs₂ : B :: (A :: Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] lt (var 0) Q' := Prf.hyp0
  simpa only [A,B,q',Q',i',productSyntax,formula,Syn.shift,subst_changedRaw,subst_totientT] using
    changedRaw_product_at hq' hQ' hd' hi₂ (var 1) (var 0) hr₂ hs₂

/-- The actual lifted raw code passes the complete generated retention test in iPRA. -/
theorem changedRaw_retained :
    Γ ⊢[PRAAx] neg (retention Q (changedRaw q Q i) ≐ zero) :=
  .iffMpr (retention_reflects Q (changedRaw q Q i)) <|
    .andI (changedRaw_identity hq hQ hdiv hi)
      (.andI (changedRaw_support hq hQ hdiv hi)
        (.andI (changedRaw_product hq hQ hdiv hi) (changedRaw_nonprincipal hq hQ hdiv hi)))

/-- A live source at positive divisible levels computes a live target with the exact lifted table. -/
theorem changedIndex_live :
    Γ ⊢[PRAAx] lt (changedIndex q Q i) (count Q) ⋏
      entry (block Q) (changedIndex q Q i) ≐ pairT (totientT Q) (rawTable (changedRaw q Q i) Q (totientT Q)) :=
  changedIndex_lookup_of_dvd q Q i hq hQ hdiv hi (changedRaw_retained hq hQ hdiv hi)

/-- Every live residue of that actual target packet reads the lifted source digit. -/
theorem changedIndex_digit (r : PTm n) (hr : Γ ⊢[PRAAx] lt r Q) :
    Γ ⊢[PRAAx] entry (sndT (entry (block Q) (changedIndex q Q i))) r ≐
      liftDigit (sndT (entry (block q) i)) q Q r :=
  changedIndex_digit_of_dvd q Q i r hq hQ hdiv hi (changedRaw_retained hq hQ hdiv hi) hr

end PositiveLevels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelExponentPacketValidity
