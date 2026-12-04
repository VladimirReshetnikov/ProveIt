import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterSubgroupCheck

/-! Transport subgroup laws through the actual stored update and
verify the fixed-body scan by quantifier-free induction. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupScanInvariant

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open RetainedCharacterSubgroupReturn (member subst_member member_congr productClosed quotientClosed
  product_at quotient_at)
open RetainedCharacterEnlargedSubgroup (unitSupported unit_supported_at enlargedBody enlargedData
  subst_enlargedData enlarged_body_at enlarged_bit_iff enlarged_member_iff accepts_generator accepts_old_member)
open RetainedCharacterEnlargementClosure (subgroup subst_subgroup enlarged_subgroup)
open RetainedCharacterSubgroupScan (tableBody next subst_next next_at next_length table_member_range
  scan subst_scan scan_zero scan_succ_unit scan_succ_nonunit)
open RetainedCharacterSubgroupCheck (check subst_check subgroup_of_check check_of_subgroup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Membership is unchanged by encoding the checked enlargement in
the guarded finite sequence, including outside its width. -/
theorem next_member_iff (q u T a : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (member tableBody (next q u T) a)
      (member (enlargedBody tableBody) (enlargedData q u T) a) := by
  have decoded := enlarged_member_iff (Γ := Γ) tableBody q u T a
  have bit := enlarged_bit_iff (Γ := Γ) tableBody q u T a
  have w := next_length (Γ := Γ) q u T
  have body := enlarged_body_at (Γ := Γ) tableBody q u T a
  refine .iffI (.impI ?_) (.impI ?_)
  · have ha := lt_congr (.eqRefl a) w.wk (table_member_range (next q u T) a Prf.hyp0)
    have read := next_at q u T a ha
    exact body.wk.eqTrans (read.eqSymm.eqTrans Prf.hyp0)
  · have ha := decoded.wk.iffMp Prf.hyp0
    have read := next_at q u T a ha.andE₁
    exact read.eqTrans (bit.wk.iffMpr ha)

/-- A unit enlargement produces a valid subgroup in the same fixed
table representation used before the update. -/
theorem next_subgroup (q u T : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (h : Γ ⊢[PRAAx] subgroup tableBody q T) :
    Γ ⊢[PRAAx] subgroup tableBody q (next q u T) := by
  let E := enlargedBody tableBody
  let D := enlargedData q u T
  let S := next q u T
  have base : Γ ⊢[PRAAx] subgroup E q D := enlarged_subgroup tableBody q u T hq hu h
  have hi : Γ ⊢[PRAAx] member tableBody S (rem one q) :=
    (next_member_iff q u T (rem one q)).iffMpr base.andE₁
  have hs : Γ ⊢[PRAAx] unitSupported tableBody q S := by
    refine .allI (.impI ?_)
    let sh := fun t : PTm n => Syn.shift t
    let a : PTm (n+1) := var 0
    let Δ := member tableBody (next (sh q) (sh u) (sh T)) a :: Γ.map Fm.shift
    have base' : Γ.map Fm.shift ⊢[PRAAx] subgroup E (sh q) (enlargedData (sh q) (sh u) (sh T)) := by
      simpa only [Fm.shift,Syn.shift,sh,D,subst_subgroup,subst_enlargedData] using base.shift
    have ha : Δ ⊢[PRAAx] member tableBody (next (sh q) (sh u) (sh T)) a := Prf.hyp0
    have out := unit_supported_at E (sh q) _ a base'.wk.andE₂.andE₁
      ((next_member_iff (sh q) (sh u) (sh T) a).iffMp ha)
    change (member tableBody (Syn.shift S) a :: Γ.map Fm.shift) ⊢[PRAAx]
      lt a (Syn.shift q) ⋏ gcd a (Syn.shift q) ≐ one
    simpa only [sh,S,Syn.shift,subst_next] using out
  have hp : Γ ⊢[PRAAx] productClosed tableBody q S := by
    refine .allI (.allI (.impI ?_))
    let sh := fun t : PTm n => Syn.shift (Syn.shift t)
    let a : PTm (n+2) := var 1
    let b : PTm (n+2) := var 0
    let S' := next (sh q) (sh u) (sh T)
    let Δ := (member tableBody S' a ⋏ member tableBody S' b) :: (Γ.map Fm.shift).map Fm.shift
    have base' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] subgroup E (sh q) (enlargedData (sh q) (sh u) (sh T)) := by
      simpa only [Fm.shift,Syn.shift,sh,D,subst_subgroup,subst_enlargedData] using base.shift.shift
    have pair : Δ ⊢[PRAAx] member tableBody S' a ⋏ member tableBody S' b := Prf.hyp0
    have hprod := product_at E (sh q) _ a b base'.wk.andE₂.andE₂.andE₁
      ((next_member_iff (sh q) (sh u) (sh T) a).iffMp pair.andE₁)
      ((next_member_iff (sh q) (sh u) (sh T) b).iffMp pair.andE₂)
    have out := (next_member_iff (sh q) (sh u) (sh T) (rem (a*b) (sh q))).iffMpr hprod
    change ((member tableBody (sh S) a ⋏ member tableBody (sh S) b) :: (Γ.map Fm.shift).map Fm.shift)
      ⊢[PRAAx] member tableBody (sh S) (rem (a*b) (sh q))
    simpa only [sh,S,S',Syn.shift,subst_next] using out
  have hc : Γ ⊢[PRAAx] quotientClosed tableBody q S := by
    refine .allI (.allI (.impI ?_))
    let sh := fun t : PTm n => Syn.shift (Syn.shift t)
    let a : PTm (n+2) := var 1
    let b : PTm (n+2) := var 0
    let S' := next (sh q) (sh u) (sh T)
    let Δ := (lt b (sh q) ⋏ member tableBody S' a ⋏ member tableBody S' (rem (a*b) (sh q))) ::
      (Γ.map Fm.shift).map Fm.shift
    have base' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] subgroup E (sh q) (enlargedData (sh q) (sh u) (sh T)) := by
      simpa only [Fm.shift,Syn.shift,sh,D,subst_subgroup,subst_enlargedData] using base.shift.shift
    have pair : Δ ⊢[PRAAx] lt b (sh q) ⋏ member tableBody S' a ⋏ member tableBody S' (rem (a*b) (sh q)) := Prf.hyp0
    have hquo := quotient_at E (sh q) _ a b base'.wk.andE₂.andE₂.andE₂ pair.andE₁
      ((next_member_iff (sh q) (sh u) (sh T) a).iffMp pair.andE₂.andE₁)
      ((next_member_iff (sh q) (sh u) (sh T) (rem (a*b) (sh q))).iffMp pair.andE₂.andE₂)
    have out := (next_member_iff (sh q) (sh u) (sh T) b).iffMpr hquo
    change ((lt b (sh q) ⋏ member tableBody (sh S) a ⋏ member tableBody (sh S) (rem (a*b) (sh q))) ::
      (Γ.map Fm.shift).map Fm.shift) ⊢[PRAAx] member tableBody (sh S) b
    simpa only [sh,S,S',Syn.shift,subst_next] using out
  exact .andI hi (.andI hs (.andI hp hc))

theorem check_next (q u T : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (h : Γ ⊢[PRAAx] check q T ≐ one) :
    Γ ⊢[PRAAx] check q (next q u T) ≐ one :=
  check_of_subgroup q (next q u T) (next_length q u T)
    (next_subgroup q u T hq hu (subgroup_of_check q T h).andE₂)

private theorem check_congr (q : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] check q A ≐ check q B := by
  ipra_congr (check (var 0) (var 1) : PTm 2) with [.eqRefl q,h] using [subst_check]

/-- The primitive recursion preserves the subgroup checker at each stage. -/
theorem scan_check (q T k : PTm n) (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] check q T ≐ one) :
    Γ ⊢[PRAAx] check q (scan q T k) ≐ one := by
  let q' := Syn.shift q
  let T' := Syn.shift T
  have hq' : Γ.map Fm.shift ⊢[PRAAx] le two q' := by
    simpa only [q',Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using Order.shift_le hq
  have all : Γ ⊢[PRAAx] .all (check q' (scan q' T' (var 0)) ≐ one) := by
    ipra_qfind (trivial) [subst_scan,subst_check]
    · simpa only [q',T',Syn.subst_inst_shift] using (check_congr q (scan_zero q T)).eqTrans h
    · let i : PTm (n+1) := var 0
      let S := scan q' T' i
      let Δ := (check q' S ≐ one) :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] check q' S ≐ one := Prf.hyp0
      have nextCheck : Δ ⊢[PRAAx] check q' (scan q' T' (succ i)) ≐ one :=
        .orE (eq_or_ne (gcd i q') one)
          ((check_congr q' (scan_succ_unit q' T' i Prf.hyp0)).eqTrans (check_next q' i S hq'.wk.wk Prf.hyp0 ih.wk))
          ((check_congr q' (scan_succ_nonunit q' T' i Prf.hyp0)).eqTrans ih.wk)
      simpa only [q',T',i,subst_repl_shift] using nextCheck
  simpa only [q',T',subst_scan,subst_check,Fm.subst_eq,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using all.allE k

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupScanInvariant
