import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterExponentInvariant

/-! The synchronized scan preserves the seeded exponent of every
original subgroup member. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterExponentPreservation

open_ipra
open RetainedCharacterSubgroupReturn (member subst_member first_return_member)
open RetainedCharacterEnlargedSubgroup (unit_supported_at)
open RetainedCharacterSubgroupScan (tableBody scan subst_scan scan_zero)
open RetainedCharacterSubgroupCheck (check subst_check subgroup_of_check)
open RetainedCharacterSubgroupScanInvariant (scan_check)
open RetainedCharacterSubgroupScanCoverage (scan_preserves_member_succ)
open RetainedCharacterExponentScan (scanExponents subst_scanExponents exp_scan_zero exp_scan_succ_unit_row
  exp_scan_succ_nonunit next_exp_at)
open RetainedCharacterExponentTransport (next_exp_preserves)
open RetainedCharacterExponentCheck (expCheck subst_expCheck exponent_bound_at)
open RetainedCharacterExponentInvariant (exp_scan_invariant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def preserved (q H W a k : PTm n) : Fm PTm n :=
  member tableBody (scan q H k) a ⋏
    (inst2 tableBody a (scanExponents q H W k) ≐ inst2 tableBody a W)

ipra_subst preserved [subst_member,subst_scan,subst_scanExponents,subst_inst2]

/-- The actual PR exponent scan preserves every exponent on the
initial subgroup, at every stage. -/
theorem exp_scan_preserves (q H W a k : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] check q H ≐ one) (he : Γ ⊢[PRAAx] expCheck q H W ≐ one)
    (ha : Γ ⊢[PRAAx] member tableBody H a) :
    Γ ⊢[PRAAx] member tableBody (scan q H k) a ⋏
      (inst2 tableBody a (scanExponents q H W k) ≐ inst2 tableBody a W) := by
  let q' := Syn.shift q
  let H' := Syn.shift H
  let W' := Syn.shift W
  let a' := Syn.shift a
  have hq' : Γ.map Fm.shift ⊢[PRAAx] le two q' := by
    simpa only [q',Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using Order.shift_le hq
  have hg' : Γ.map Fm.shift ⊢[PRAAx] check q' H' ≐ one := by
    simpa only [q',H',Fm.shift,Syn.shift,Fm.subst_eq,subst_check,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hg.shift
  have he' : Γ.map Fm.shift ⊢[PRAAx] expCheck q' H' W' ≐ one := by
    simpa only [q',H',W',Fm.shift,Syn.shift,Fm.subst_eq,subst_expCheck,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using he.shift
  have all : Γ ⊢[PRAAx] .all (preserved q' H' W' a' (var 0)) := by
    ipra_qfind (by exact ⟨trivial,trivial⟩) [subst_preserved]
    · have base : Γ ⊢[PRAAx] preserved q H W a zero :=
        .andI ((congrInst2 tableBody (.eqRefl a) (scan_zero q H)).eqTrans ha)
          (congrInst2 tableBody (.eqRefl a) (exp_scan_zero q H W))
      simpa only [q',H',W',a',Syn.subst_inst_shift] using base
    · let i : PTm (n+1) := var 0
      let A := scan q' H' i
      let B := scanExponents q' H' W' i
      let Δ := preserved q' H' W' a' i :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] preserved q' H' W' a' i := Prf.hyp0
      have keep := scan_preserves_member_succ q' H' i a' hq'.wk hg'.wk ih.andE₁
      have group := (subgroup_of_check (Γ := Δ) q' A (scan_check q' H' i hq'.wk hg'.wk)).andE₂
      have law := exp_scan_invariant (Γ := Δ) q' H' W' i hq'.wk hg'.wk he'.wk
      have hr := (unit_supported_at tableBody q' A a' group.andE₂.andE₁ ih.andE₁).andE₁
      have pos := Common.pos_of_two_le (hq'.wk (ψ := preserved q' H' W' a' i))
      have step : Δ ⊢[PRAAx] inst2 tableBody a' (scanExponents q' H' W' (succ i)) ≐
          inst2 tableBody a' B := by
        refine .orE (eq_or_ne (gcd i q') one) ?_ ?_
        · let Θ := (gcd i q' ≐ one) :: Δ
          have hu : Θ ⊢[PRAAx] gcd i q' ≐ one := Prf.hyp0
          have hf := exponent_bound_at q' A B _ law.andE₂.andE₁.wk
            (first_return_member tableBody q' i A pos.wk hu group.andE₁.wk)
          have retained := next_exp_preserves q' i A B a' pos.wk hu group.wk law.andE₁.wk
            law.andE₂.andE₂.wk hf ih.andE₁.wk
            (exponent_bound_at q' A B a' law.andE₂.andE₁.wk ih.andE₁.wk)
          exact (exp_scan_succ_unit_row q' H' W' i a' hu hr.wk).eqTrans
            ((next_exp_at q' i A B a' hr.wk).eqSymm.eqTrans retained)
        · exact congrInst2 tableBody (.eqRefl a') (exp_scan_succ_nonunit q' H' W' i Prf.hyp0)
      have out : Δ ⊢[PRAAx] preserved q' H' W' a' (succ i) :=
        .andI keep (step.eqTrans ih.andE₂)
      simpa only [q',H',W',a',i,subst_repl_shift] using out
  have out : Γ ⊢[PRAAx] preserved q H W a k := by
    simpa only [q',H',W',a',subst_preserved,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE k
  exact out

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterExponentPreservation
