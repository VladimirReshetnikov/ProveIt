import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterSubgroupScanInvariant

/-! Every original unit reaches the guarded subgroup table after its
index has been scanned. Previously inserted units stay present. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupScanCoverage

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open RetainedCharacterSubgroupReturn (member subst_member member_congr)
open RetainedCharacterEnlargedSubgroup (unit_supported_at enlarged_member_iff
  accepts_old_member accepts_generator)
open RetainedCharacterSubgroupScan (tableBody next scan subst_scan scan_succ_unit scan_succ_nonunit)
open RetainedCharacterSubgroupCheck (check subst_check subgroup_of_check)
open RetainedCharacterSubgroupScanInvariant (next_member_iff scan_check)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem transport_member {T S a : PTm n} (eq : Γ ⊢[PRAAx] T ≐ S)
    (h : Γ ⊢[PRAAx] member tableBody T a) : Γ ⊢[PRAAx] member tableBody S a :=
  (congrInst2 tableBody (.eqRefl a) eq).eqSymm.eqTrans h

/-- One more scan index preserves every already present member. -/
theorem scan_preserves_member_succ (q T k a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (start : Γ ⊢[PRAAx] check q T ≐ one)
    (ha : Γ ⊢[PRAAx] member tableBody (scan q T k) a) :
    Γ ⊢[PRAAx] member tableBody (scan q T (succ k)) a := by
  let S := scan q T k
  have old := (subgroup_of_check q S (scan_check q T k hq start)).andE₂
  have range := (unit_supported_at tableBody q S a old.andE₂.andE₁ ha).andE₁
  let A := gcd k q ≐ one
  refine .orE (eq_or_ne (gcd k q) one) ?_ ?_
  · have accepted := accepts_old_member tableBody q k S a (Common.pos_of_two_le hq.wk)
        (Prf.hyp0 (φ := A) (Γ := Γ)) old.andE₁.wk old.andE₂.andE₂.andE₁.wk old.andE₂.andE₂.andE₂.wk
        ha.wk range.wk
    have fresh := (next_member_iff q k S a).iffMpr ((enlarged_member_iff tableBody q k S a).iffMpr accepted)
    exact transport_member (scan_succ_unit q T k Prf.hyp0).eqSymm fresh
  · exact transport_member (scan_succ_nonunit q T k Prf.hyp0).eqSymm ha.wk

/-- Scanning the index of an original unit places it in the next table. -/
theorem scan_inserts_unit (q T k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (start : Γ ⊢[PRAAx] check q T ≐ one)
    (hkr : Γ ⊢[PRAAx] lt k q) (hku : Γ ⊢[PRAAx] gcd k q ≐ one) :
    Γ ⊢[PRAAx] member tableBody (scan q T (succ k)) k := by
  let S := scan q T k
  have old := (subgroup_of_check q S (scan_check q T k hq start)).andE₂
  have accepted := accepts_generator tableBody q k S (Common.pos_of_two_le hq) hku
    old.andE₁ old.andE₂.andE₂.andE₁ old.andE₂.andE₂.andE₂
  have fresh := (next_member_iff q k S (rem k q)).iffMpr
    ((enlarged_member_iff tableBody q k S (rem k q)).iffMpr accepted)
  exact member_congr tableBody (scan q T (succ k)) (rem_small (Common.pos_of_two_le hq) hkr)
    (transport_member (scan_succ_unit q T k hku).eqSymm fresh)

private def coverage (q T a k : PTm n) : Fm PTm n :=
  lt a k ⟶ member tableBody (scan q T k) a

ipra_subst coverage [subst_member,subst_scan]

/-- Every unit below the scanned prefix already belongs to the
computed subgroup table. -/
theorem scan_covers_prefix (q T a k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (start : Γ ⊢[PRAAx] check q T ≐ one)
    (ha : Γ ⊢[PRAAx] lt a q) (hu : Γ ⊢[PRAAx] gcd a q ≐ one)
    (hk : Γ ⊢[PRAAx] lt a k) :
    Γ ⊢[PRAAx] member tableBody (scan q T k) a := by
  let q' := Syn.shift q
  let T' := Syn.shift T
  let a' := Syn.shift a
  have hq' : Γ.map Fm.shift ⊢[PRAAx] le two q' := by
    simpa only [q',Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using Order.shift_le hq
  have hS : Γ.map Fm.shift ⊢[PRAAx] check q' T' ≐ one := by
    simpa only [q',T',Fm.shift,Syn.shift,Fm.subst_eq,subst_check,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using start.shift
  have hr := Order.shift_lt ha
  have hu' := Gcd.shift_coprime hu
  have all : Γ ⊢[PRAAx] .all (coverage q' T' a' (var 0)) := by
    ipra_qfind (by exact ⟨trivial,trivial⟩) [subst_coverage]
    · have base : Γ ⊢[PRAAx] coverage q T a zero :=
        .impI (.botE _ (le_lt_absurd _ (zero_le a) Prf.hyp0))
      simpa only [q',T',a',Syn.subst_inst_shift] using base
    · let i : PTm (n+1) := var 0
      let I := coverage q' T' a' i
      let A := lt a' (succ i)
      let Δ := I :: Γ.map Fm.shift
      have step : Δ ⊢[PRAAx] coverage q' T' a' (succ i) := by
        refine .impI (.orE (Order.lt_succ_cases (Prf.hyp0 (φ := A) (Γ := Δ))) ?_ ?_)
        · exact scan_preserves_member_succ q' T' i a' hq'.wk.wk.wk hS.wk.wk.wk
            (.impE (Prf.hyp0 (φ := I) (Γ := Γ.map Fm.shift)).wk.wk Prf.hyp0)
        · let Θ := (a' ≐ i) :: A :: Δ
          have eq : Θ ⊢[PRAAx] a' ≐ i := Prf.hyp0
          have unit : Θ ⊢[PRAAx] gcd i q' ≐ one :=
            (congrGcd eq.eqSymm (.eqRefl q')).eqTrans hu'.wk.wk.wk
          have inserted := scan_inserts_unit q' T' i hq'.wk.wk.wk hS.wk.wk.wk
            (lt_congr eq (.eqRefl q') hr.wk.wk.wk) unit
          exact member_congr tableBody _ eq.eqSymm inserted
      simpa only [q',T',a',i,subst_repl_shift] using step
  have h : Γ ⊢[PRAAx] coverage q T a k := by
    simpa only [q',T',a',subst_coverage,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE k
  exact .impE h hk

/-- Scanning the actual residue range includes every original unit. -/
theorem scan_covers_units (q T a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (start : Γ ⊢[PRAAx] check q T ≐ one) (ha : Γ ⊢[PRAAx] lt a q)
    (hu : Γ ⊢[PRAAx] gcd a q ≐ one) :
    Γ ⊢[PRAAx] member tableBody (scan q T q) a :=
  scan_covers_prefix q T a q hq start ha hu ha

/-- The final table represents exactly the original unit group. -/
theorem scan_all_units_iff (q T a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (start : Γ ⊢[PRAAx] check q T ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (member tableBody (scan q T q) a) (lt a q ⋏ gcd a q ≐ one) := by
  have finalGroup := (subgroup_of_check q (scan q T q) (scan_check q T q hq start)).andE₂
  exact .iffI
    (.impI (unit_supported_at tableBody q (scan q T q) a finalGroup.andE₂.andE₁.wk Prf.hyp0))
    (.impI (scan_covers_units q T a hq.wk start.wk Prf.hyp0.andE₁ Prf.hyp0.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupScanCoverage
