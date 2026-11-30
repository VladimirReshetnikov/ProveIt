import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.CommonLemmas

/-! A uniform signed Abel estimate by quantifier-free object induction.
The three input PR symbols may read an additional common parameter. -/
namespace GRHPort.SignedAbel
open_ipra exports
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev val (f : PR 2) (i z : PTm n) := ap2 f i z
private abbrev body (f : PR 2) : PTm 2 := val f (var 0) (var 1)
private abbrev weighted (f w : PR 2) : PTm 2 := body f * body w
abbrev prefixValue (f : PR 2) (i z : PTm n) := ap2 (sumF (body f)) i z
abbrev total (f w : PR 2) (i z : PTm n) := ap2 (sumF (weighted f w)) i z

private theorem part_step (f : PR 2) (i z : PTm n) : Γ ⊢[PRAAx]
    prefixValue f (succ i) z ≐ prefixValue f i z + val f i z := by
  simpa [inst2, body, val] using sum_succ' (Γ := Γ) (body f) i z
private theorem total_step (f w : PR 2) (i z : PTm n) : Γ ⊢[PRAAx]
    total f w (succ i) z ≐ total f w i z + val f i z*val w i z := by
  simpa [inst2, body, weighted, val] using sum_succ' (Γ := Γ) (weighted f w) i z

private abbrev balance (tp tm pp pm b v v0 : PTm n) :=
  le (tp + pm*v + b*v) (tm + pp*v + b*v0)

private theorem advance {tp tm pp pm b v v0 w p m : PTm n}
    (h : Γ ⊢[PRAAx] balance tp tm pp pm b v v0)
    (hw : Γ ⊢[PRAAx] le w v)
    (hs : Γ ⊢[PRAAx] le (pp+p) (pm+m+b)) :
    Γ ⊢[PRAAx] balance (tp+p*v) (tm+m*v) (pp+p) (pm+m) b w v0 := by
  let d := monus (tm + pp*v + b*v0) (tp + pm*v + b*v)
  let e := monus v w
  let g := monus (pm+m+b) (pp+p)
  apply le_of_eq_add (d := d+e*g)
  dsimp only [d,e,g]
  ipra_lc natEq (eq_add_of_le h) +
      𝔞 (monus (pm+m+b) (pp+p)) * natEq (eq_add_of_le hw) +
      (𝔞 v - 𝔞 w) * natEq (eq_add_of_le hs)

abbrev invariant (p m w : PR 2) (j z b : PTm n) := balance
    (total p w j z) (total m w j z) (prefixValue p j z) (prefixValue m j z)
    b (val w j z) (val w zero z)

abbrev successive (p m w : PR 2) (j z b : PTm n) :=
    le (val w (succ j) z) (val w j z) ⋏
    le (prefixValue p (succ j) z) (prefixValue m (succ j) z + b)

private theorem base (p m w : PR 2) (z b : PTm n) : Γ ⊢[PRAAx] invariant p m w zero z b := by
  apply le_of_eq_add (d := zero)
  refine withEq (sum_zero (weighted p w) z) fun hp =>
    withEq (sum_zero (weighted m w) z) fun hm =>
    withEq (sum_zero (body p) z) fun gp =>
    withEq (sum_zero (body m) z) fun gm => ?_
  apply deriveNat; ipra_simps; rw [hp,hm,gp,gm]; ring

private theorem step (p m w : PR 2) (j z b : PTm n)
    (h : Γ ⊢[PRAAx] invariant p m w j z b)
    (g : Γ ⊢[PRAAx] successive p m w j z b) : Γ ⊢[PRAAx] invariant p m w (succ j) z b := by
  have hp := part_step (Γ := Γ) p j z
  have hm := part_step (Γ := Γ) m j z
  have tp := total_step (Γ := Γ) p w j z
  have tm := total_step (Γ := Γ) m w j z
  have sg := le_congr hp (congrAdd hm (.eqRefl b)) g.andE₂
  have a := advance h g.andE₁ sg
  apply le_congr _ _ a
  · exact congrAdd (congrAdd tp.eqSymm (congrMul hm.eqSymm (.eqRefl _))) (.eqRefl _)
  · exact congrAdd (congrAdd tm.eqSymm (congrMul hp.eqSymm (.eqRefl _))) (.eqRefl _)


/-- All steps through the requested index follow from a globally decreasing
weight and an upper bound on the signed partial sums at positive indices. -/
theorem balance_from_rows (p m w : PR 2) (j z b : PTm n)
    (hs : Γ ⊢[PRAAx] Fm.all
      (successive p m w (var 0) (Syn.shift z) (Syn.shift b))) :
    Γ ⊢[PRAAx] invariant p m w j z b := by
  let P : Fm PTm (n+1) := invariant p m w (var 0) (Syn.shift z) (Syn.shift b)
  have all : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P (le_QF _ _) ?_ ?_
    · simpa [P,invariant,balance,total,prefixValue,val] using (base (Γ := Γ) p m w z b)
    · simp only [P,invariant,balance,subst_le,PTm.subst_mul,PTm.subst_add,
        total,prefixValue,val,subst_ap2,Syn.subst_var,Syn.repl_zero,subst_repl_shift,
        LeanProofs.ConciseIPRA.PTm.subst_zero]
      exact step p m w _ _ _ Prf.hyp0 hs.allOpen.wk
  simpa [P,invariant,balance,total,prefixValue,val] using all.allE j

/-- If the signed total vanishes at j then the bound is the total
variation of the weight multiplied by the signed-prefix bound. -/
theorem zero_mass_budget (p m w : PR 2) (j z b : PTm n)
    (equal : Γ ⊢[PRAAx] prefixValue p j z ≐ prefixValue m j z)
    (hs : Γ ⊢[PRAAx] Fm.all
      (successive p m w (var 0) (Syn.shift z) (Syn.shift b))) :
    Γ ⊢[PRAAx] le (total p w j z + b * val w j z) (total m w j z + b * val w zero z) := by
  have e := eq_add_of_le (balance_from_rows p m w j z b hs)
  apply le_of_eq_add (d := monus
    (total m w j z + prefixValue p j z * val w j z + b * val w zero z)
    (total p w j z + prefixValue m j z * val w j z + b * val w j z))
  ipra_lc natEq e - 𝔞 (val w j z) * natEq equal

/-- With a possibly nonzero final signed mass the cost is the initial
weight times the prefix bound. This covers all tails after a full period. -/
theorem endpoint_budget (p m w : PR 2) (j z b : PTm n)
    (last : Γ ⊢[PRAAx] le (prefixValue p j z) (prefixValue m j z+b))
    (hs : Γ ⊢[PRAAx] Fm.all
      (successive p m w (var 0) (Syn.shift z) (Syn.shift b))) :
    Γ ⊢[PRAAx] le (total p w j z) (total m w j z+b*val w zero z) := by
  have e := eq_add_of_le (balance_from_rows p m w j z b hs)
  let D := monus (total m w j z + prefixValue p j z * val w j z + b * val w zero z)
    (total p w j z + prefixValue m j z * val w j z + b * val w j z)
  apply le_of_eq_add (d := D+val w j z * monus (prefixValue m j z+b) (prefixValue p j z))
  dsimp only [D]
  ipra_lc natEq e + 𝔞 (val w j z) * natEq (eq_add_of_le last)

#print axioms endpoint_budget
#print axioms balance_from_rows
#print axioms zero_mass_budget
end GRHPort.SignedAbel
