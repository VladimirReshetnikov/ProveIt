import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterExponentCheck

/-! The exponent laws hold at every stage of the synchronized scan. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterExponentInvariant

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one)
open RawExponentTableProgram (totientT)
open RetainedCyclicCharacter (unitPower)
open RetainedCharacterSubgroupReturn (member firstReturn first_return_member)
open RetainedCharacterEnlargementClosure (subgroup subst_subgroup)
open RetainedCharacterSubgroupScan (tableBody next subst_next next_length table_member_range
  scan subst_scan scan_zero scan_succ_unit scan_succ_nonunit)
open RetainedCharacterSubgroupCheck (check subst_check subgroup_of_check)
open RetainedCharacterSubgroupScanInvariant (scan_check)
open RetainedCharacterCosetExtension (extendedExponent)
open RetainedCharacterSubgroupLift (exponentLaw)
open RetainedCharacterExponentScan (seedExponents scanExponents subst_scanExponents exp_scan_zero
  nextExponents subst_nextExponents next_exp_at exp_scan_succ exp_scan_succ_nonunit)
open RetainedCharacterExponentTransport (next_exp_preserves next_exp_product)
open RetainedCharacterExponentCheck (invariant subst_invariant exponentBound exponent_bound_at
  expCheck subst_expCheck invariant_of_exp_check exp_check_of_invariant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem old_first_return_bound (q u H W : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hg : Γ ⊢[PRAAx] subgroup tableBody q H) (h : Γ ⊢[PRAAx] invariant q H W) :
    Γ ⊢[PRAAx] lt (inst2 tableBody (unitPower q u (firstReturn tableBody q u H)) W) (totientT q) :=
  exponent_bound_at q H W _ h.andE₂.andE₁ (first_return_member tableBody q u H hq hu hg.andE₁)

private theorem shift_subgroup (q H : PTm n) (hg : Γ ⊢[PRAAx] subgroup tableBody q H) :
    Γ.map Fm.shift ⊢[PRAAx] subgroup tableBody (Syn.shift q) (Syn.shift H) := by
  simpa only [Fm.shift,Syn.shift,subst_subgroup] using hg.shift

private theorem shift_invariant (q H W : PTm n) (h : Γ ⊢[PRAAx] invariant q H W) :
    Γ.map Fm.shift ⊢[PRAAx] invariant (Syn.shift q) (Syn.shift H) (Syn.shift W) := by
  simpa only [Fm.shift,Syn.shift,subst_invariant] using h.shift

/-- The guarded exponent table after a unit update satisfies the same
identity, range and product laws on the actual updated subgroup. -/
theorem next_invariant (q u H W : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hg : Γ ⊢[PRAAx] subgroup tableBody q H) (h : Γ ⊢[PRAAx] invariant q H W) :
    Γ ⊢[PRAAx] invariant q (next q u H) (nextExponents q u H W) := by
  let H₁ := next q u H
  let W₁ := nextExponents q u H W
  have bound := old_first_return_bound q u H W hq hu hg h
  have atId : Γ ⊢[PRAAx] inst2 tableBody (rem one q) W₁ ≐ zero :=
    (next_exp_preserves q u H W (rem one q) hq hu hg h.andE₁ h.andE₂.andE₂ bound hg.andE₁
      (exponent_bound_at q H W (rem one q) h.andE₂.andE₁ hg.andE₁)).eqTrans h.andE₁
  have range : Γ ⊢[PRAAx] exponentBound q H₁ W₁ := by
    refine .allI (.impI ?_)
    let sh := fun x : PTm n => Syn.shift x
    let a : PTm (n+1) := var 0
    let H' := next (sh q) (sh u) (sh H)
    let W' := nextExponents (sh q) (sh u) (sh H) (sh W)
    let Δ := member tableBody H' a :: Γ.map Fm.shift
    have ha : Δ ⊢[PRAAx] member tableBody H' a := Prf.hyp0
    have ar : Δ ⊢[PRAAx] lt a (sh q) :=
      lt_congr (.eqRefl _) (next_length (sh q) (sh u) (sh H)) (table_member_range H' a ha)
    have out : Δ ⊢[PRAAx] lt (inst2 tableBody a W') (totientT (sh q)) :=
      lt_congr (next_exp_at (sh q) (sh u) (sh H) (sh W) a ar).eqSymm (.eqRefl _)
        (rem_lt' (phi_pos (Common.pos_shift hq).wk) _)
    change (member tableBody (sh H₁) a :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (inst2 tableBody a (sh W₁)) (totientT (sh q))
    simpa only [Δ,H',W',H₁,W₁,sh,Syn.shift,subst_next,subst_nextExponents] using out
  have law : Γ ⊢[PRAAx] exponentLaw tableBody tableBody q H₁ W₁ := by
    refine .allI (.allI (.impI ?_))
    let sh := fun x : PTm n => Syn.shift (Syn.shift x)
    let a : PTm (n+2) := var 1
    let b : PTm (n+2) := var 0
    let H' := next (sh q) (sh u) (sh H)
    let W' := nextExponents (sh q) (sh u) (sh H) (sh W)
    let Δ := (member tableBody H' a ⋏ member tableBody H' b) :: (Γ.map Fm.shift).map Fm.shift
    have hp : Δ ⊢[PRAAx] (sh q) ≐ succ (pred (sh q)) := (Common.pos_shift (Common.pos_shift hq)).wk
    have uv : Δ ⊢[PRAAx] gcd (sh u) (sh q) ≐ one := (Gcd.shift_coprime (Gcd.shift_coprime hu)).wk
    have g' : Δ ⊢[PRAAx] subgroup tableBody (sh q) (sh H) :=
      (shift_subgroup _ _ (shift_subgroup _ _ hg)).wk
    have h' : Δ ⊢[PRAAx] invariant (sh q) (sh H) (sh W) :=
      (shift_invariant _ _ _ (shift_invariant _ _ _ h)).wk
    have pair : Δ ⊢[PRAAx] member tableBody H' a ⋏ member tableBody H' b := Prf.hyp0
    have out : Δ ⊢[PRAAx] inst2 tableBody (rem (a*b) (sh q)) W' ≐
        rem (inst2 tableBody a W'+inst2 tableBody b W') (totientT (sh q)) :=
      next_exp_product (sh q) (sh u) (sh H) (sh W) a b hp uv g' h'.andE₁ h'.andE₂.andE₂
        (old_first_return_bound (sh q) (sh u) (sh H) (sh W) hp uv g' h') pair.andE₁ pair.andE₂
    change ((member tableBody (sh H₁) a ⋏ member tableBody (sh H₁) b) :: (Γ.map Fm.shift).map Fm.shift)
      ⊢[PRAAx] inst2 tableBody (rem (a*b) (sh q)) (sh W₁) ≐
        rem (inst2 tableBody a (sh W₁)+inst2 tableBody b (sh W₁)) (totientT (sh q))
    simpa only [Δ,H',W',H₁,W₁,sh,Syn.shift,subst_next,subst_nextExponents] using out
  exact .andI atId (.andI range law)

private theorem exp_check_congr (q : PTm n) {H K W V : PTm n}
    (ha : Γ ⊢[PRAAx] H ≐ K) (hb : Γ ⊢[PRAAx] W ≐ V) :
    Γ ⊢[PRAAx] expCheck q H W ≐ expCheck q K V := by
  ipra_congr (expCheck (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl q,ha,hb] using [subst_expCheck]

/-- One quantifier-free induction certifies every exponent table in
the synchronized scan. -/
theorem exp_scan_check (q H W k : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] check q H ≐ one) (hs : Γ ⊢[PRAAx] expCheck q H W ≐ one) :
    Γ ⊢[PRAAx] expCheck q (scan q H k) (scanExponents q H W k) ≐ one := by
  let q' := Syn.shift q
  let H' := Syn.shift H
  let W' := Syn.shift W
  have qpos := Common.pos_of_two_le hq
  have hg' : Γ.map Fm.shift ⊢[PRAAx] check q' H' ≐ one := by
    simpa only [q',H',Fm.shift,Syn.shift,subst_check,Fm.subst_eq,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hg.shift
  have hq' : Γ.map Fm.shift ⊢[PRAAx] le two q' := by
    simpa only [q',Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using Order.shift_le hq
  have all : Γ ⊢[PRAAx] .all (expCheck q' (scan q' H' (var 0)) (scanExponents q' H' W' (var 0)) ≐ one) := by
    ipra_qfind (trivial) [subst_expCheck,subst_scan,subst_scanExponents]
    · have base := (exp_check_congr q (scan_zero q H) (exp_scan_zero q H W)).eqTrans hs
      simpa only [q',H',W',Syn.subst_inst_shift] using base
    · let i : PTm (n+1) := var 0
      let A := scan q' H' i
      let B := scanExponents q' H' W' i
      let Δ := (expCheck q' A B ≐ one) :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] expCheck q' A B ≐ one := Prf.hyp0
      have old : Δ ⊢[PRAAx] (LeanProofs.IPRA.Foundations.SequenceComposition.length A ≐ q') ⋏ subgroup tableBody q' A :=
        subgroup_of_check q' A (scan_check q' H' i hq'.wk hg'.wk)
      have nextCheck : Δ ⊢[PRAAx] expCheck q' (scan q' H' (succ i)) (scanExponents q' H' W' (succ i)) ≐ one := by
        refine .orE (eq_or_ne (gcd i q') one) ?_ ?_
        · let Θ := (gcd i q' ≐ one) :: Δ
          have z : Θ ⊢[PRAAx] gcd i q' ≐ one := Prf.hyp0
          have hE := (exp_scan_succ q' H' W' i).eqTrans (sel_one (eqb_of_eq z))
          have hH := scan_succ_unit q' H' i z
          have lifted : Θ ⊢[PRAAx] invariant q' (next q' i A) (nextExponents q' i A B) :=
            next_invariant q' i A B (Common.pos_shift qpos).wk.wk z old.andE₂.wk
              (invariant_of_exp_check q' A B old.andE₁.wk ih.wk)
          exact (exp_check_congr q' hH hE).eqTrans (exp_check_of_invariant _ _ _ lifted)
        · exact (exp_check_congr q' (scan_succ_nonunit q' H' i Prf.hyp0)
            (exp_scan_succ_nonunit q' H' W' i Prf.hyp0)).eqTrans ih.wk
      simpa only [q',H',W',i,subst_repl_shift] using nextCheck
  simpa only [q',H',W',subst_expCheck,subst_scan,subst_scanExponents,Fm.subst_eq,Syn.subst_var,
    Syn.inst_zero,Syn.subst_inst_shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using all.allE k

theorem exp_scan_invariant (q H W k : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] check q H ≐ one) (hs : Γ ⊢[PRAAx] expCheck q H W ≐ one) :
    Γ ⊢[PRAAx] invariant q (scan q H k) (scanExponents q H W k) :=
  invariant_of_exp_check q _ _ (subgroup_of_check q _ (scan_check q H k hq hg)).andE₁
    (exp_scan_check q H W k hq hg hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterExponentInvariant
