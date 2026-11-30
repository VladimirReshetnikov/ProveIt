import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.BoundedSums

/-! Two natural PR rows, an arbitrary length and an arbitrary row parameter.
All displayed inequalities use the object calculus and its own finite sums. -/
namespace GRHPort.FiniteCauchy
open_ipra exports
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev dotBody (f g : PR 2) : PTm 2 :=
  ap2 f (var 0) (var 1) * ap2 g (var 0) (var 1)
abbrev dot (f g : PR 2) (N z : PTm n) := ap2 (sumF (dotBody f g)) N z
private abbrev sq (x : PTm n) := x*x

private theorem dot_step (f g : PR 2) (N z : PTm n) : Γ ⊢[PRAAx]
    dot f g (succ N) z ≐ dot f g N z + ap2 f N z * ap2 g N z := by
  simpa [inst2,dotBody] using sum_succ' (Γ := Γ) (dotBody f g) N z

private theorem ordered (x y : PTm n) (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (two*x*y) (sq x+sq y) := by
  apply le_of_eq_add (d := sq (monus y x))
  refine withEq (eq_add_of_le h) fun e => ?_
  apply deriveNat; dsimp [sq]; ipra_simps; rw [e]; ring

theorem twice_mul (x y : PTm n) : Γ ⊢[PRAAx] le (two*x*y) (sq x + sq y) := by
  refine .orE (le_total x y) (ordered _ _ Prf.hyp0) ?_
  exact le_congr (by ipra_ring) (add_comm _ _) (ordered y x Prf.hyp0)

private abbrev budget (D X Y a b : PTm n) := le (two*a*b*D) (sq a*X+sq b*Y)
private theorem advance (D X Y a b u v : PTm n) (h : Γ ⊢[PRAAx] budget D X Y a b) :
    Γ ⊢[PRAAx] budget (D+u*v) (X+u*u) (Y+v*v) a b := by
  have hh := Common.add_le_add h (twice_mul (a*u) (b*v))
  apply le_congr _ _ hh <;> try dsimp [sq]
  all_goals ipra_ring

theorem quadratic_budget (f g : PR 2) (N z a b : PTm n) : Γ ⊢[PRAAx]
    budget (dot f g N z) (dot f f N z) (dot g g N z) a b := by
  let P : Fm PTm (n+1) := budget (dot f g (var 0) (Syn.shift z))
     (dot f f (var 0) (Syn.shift z)) (dot g g (var 0) (Syn.shift z)) (Syn.shift a) (Syn.shift b)
  have hall : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P (le_QF _ _) ?_ ?_
    · simp only [P,budget,dot,sq,subst_le,PTm.subst_mul,PTm.subst_add,subst_ap2,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,two, one, PTm.subst_succ, PTm.subst_zero]
      apply le_of_eq_add (d := zero)
      refine withEq (sum_zero (dotBody f g) z) fun d =>
        withEq (sum_zero (dotBody f f) z) fun x =>
        withEq (sum_zero (dotBody g g) z) fun y => ?_
      apply deriveNat; ipra_simps; rw [d,x,y]; ring
    · simp only [P,budget,dot,sq,subst_le,PTm.subst_mul,PTm.subst_add,subst_ap2,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift,two, one, PTm.subst_succ, PTm.subst_zero]
      let i : PTm (n+1) := var 0
      let z' := Syn.shift z
      have hd := dot_step (Γ := P :: Γ.map Fm.shift) f g i z'
      have hx := dot_step (Γ := P :: Γ.map Fm.shift) f f i z'
      have hy := dot_step (Γ := P :: Γ.map Fm.shift) g g i z'
      have h := advance _ _ _ (Syn.shift a) (Syn.shift b) (ap2 f i z') (ap2 g i z')
                 (show P :: Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0)
      apply le_congr _ _ h
      · exact congrMul (.eqRefl _) hd.eqSymm
      · exact congrAdd (congrMul (.eqRefl _) hx.eqSymm) (congrMul (.eqRefl _) hy.eqSymm)
  simpa [P,budget,sq,dot] using hall.allE N

private theorem eliminate_positive (D X Y : PTm n) (hpos : Γ ⊢[PRAAx] le one Y)
    (h : Γ ⊢[PRAAx] budget D X Y Y D) : Γ ⊢[PRAAx] le (sq D) (X*Y) := by
  apply Common.mul_cancel_le hpos
  apply le_of_eq_add (d := monus (sq Y*X+sq D*Y) (two*Y*D*D))
  ipra_lc natEq (eq_add_of_le h)

private theorem eliminate_zero (D X Y : PTm n) (hy : Γ ⊢[PRAAx] Y ≐ zero)
    (h : Γ ⊢[PRAAx] budget D X Y one (succ X)) : Γ ⊢[PRAAx] le (sq D) (X*Y) := by
  refine .orE (zero_or_succ D) ?_ ?_
  · apply le_congr _ (.eqRefl _) (zero_le (X*Y))
    exact (congrMul Prf.hyp0 Prf.hyp0).eqTrans (zero_mul _) |>.eqSymm
  · have hd := Common.one_le_of_pos (show (D ≐ succ (pred D))::Γ ⊢[PRAAx] D ≐ succ (pred D) from Prf.hyp0)
    have hstep : (D ≐ succ (pred D))::Γ ⊢[PRAAx] le (succ X) (two*one*succ X*D) := by
      have k := mul_le_mul_left (succ X) hd
      have k' : (D ≐ succ (pred D))::Γ ⊢[PRAAx] le (succ X) (succ X*D) :=
        le_congr (by ipra_ring) (.eqRefl _) k
      apply le_trans k' (le_of_eq_add (d := succ X*D) (by ipra_ring))
    have hu : (D ≐ succ (pred D))::Γ ⊢[PRAAx] le (two*one*succ X*D) X := by
      refine le_congr (.eqRefl _) ?_ h.wk
      refine withEq hy.wk fun t => ?_
      apply deriveNat; dsimp [sq]; ipra_simps; rw [t]; ring
    exact le_lt_absurd _ (le_trans hstep hu) (le_refl (succ X))

theorem row_cauchy (f g : PR 2) (N z : PTm n) :
    Γ ⊢[PRAAx] le (sq (dot f g N z)) (dot f f N z * dot g g N z) := by
  let D := dot f g N z
  let X := dot f f N z
  let Y := dot g g N z
  refine .orE (zero_or_succ Y) ?_ ?_
  · exact eliminate_zero D X Y Prf.hyp0 (quadratic_budget f g N z one (succ X))
  · exact eliminate_positive D X Y (Common.one_le_of_pos Prf.hyp0) (quadratic_budget f g N z Y D)

/-- For each pair of PR symbols the full formula is closed in object iPRA. -/
theorem row_cauchy_closed (f g : PR 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx]
    Fm.all (Fm.all (le (sq (dot f g (var 0) (var 1)))
       (dot f f (var 0) (var 1) * dot g g (var 0) (var 1)))) :=
  .allI (.allI (row_cauchy _ _ _ _))

private abbrev ones : PR 2 := LeanProofs.IPRA.PTm.toPR (one : PTm 2)

private theorem one_entry (i z : PTm n) : Γ ⊢[PRAAx] ap2 ones i z ≐ one := by
  simpa [ones,one,ap2] using toPR_eq (Γ := Γ) (one : PTm 2) ![i,z]

private theorem length_ones (N z : PTm n) : Γ ⊢[PRAAx] dot ones ones N z ≐ N := by
  let P : Fm PTm (n+1) := dot ones ones (var 0) (Syn.shift z) ≐ var 0
  have hall : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P trivial ?_ ?_
    · simpa [P,dot] using sum_zero (Γ := Γ) (dotBody ones ones) z
    · simp only [P,dot,Fm.subst_eq,subst_ap2,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      let i : PTm (n+1) := var 0
      have next := dot_step (Γ := P :: Γ.map Fm.shift) ones ones i (Syn.shift z)
      have ih : P :: Γ.map Fm.shift ⊢[PRAAx] P := Prf.hyp0
      refine next.eqTrans ((congrAdd ih (congrMul (one_entry _ _) (one_entry _ _))).eqTrans ?_)
      ipra_ring
  simpa [P,dot] using hall.allE N

theorem energy_budget (f : PR 2) (N z B : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (le (sq (ap2 f (var 0) (Syn.shift z))) (Syn.shift B))) :
    Γ ⊢[PRAAx] le (dot f f N z) (N*B) := by
  let P : Fm PTm (n+1) := le (dot f f (var 0) (Syn.shift z)) ((var 0)*Syn.shift B)
  have hall : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P (le_QF _ _) ?_ ?_
    · simp only [P,dot,subst_le,subst_ap2,PTm.subst_mul,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact le_congr (sum_zero (dotBody f f) z).eqSymm (zero_mul B).eqSymm (le_refl _)
    · simp only [P,dot,subst_le,subst_ap2,PTm.subst_mul,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      let i : PTm (n+1) := var 0
      have het := Common.add_le_add (show P :: Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0) h.allOpen.wk
      exact le_congr (dot_step f f i (Syn.shift z)).eqSymm (by ipra_ring) het
  simpa [P,dot] using hall.allE N

/-- Common-denominator telescope cost from a uniform squared row bound. -/
theorem dyadic_budget (f : PR 2) (N z B : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (le (sq (ap2 f (var 0) (Syn.shift z))) (Syn.shift B))) :
    Γ ⊢[PRAAx] le (sq (dot f ones N z)) (N*N*B) := by
  have cs := row_cauchy (Γ := Γ) f ones N z
  have e := Common.mul_le_mul (energy_budget f N z B h) (le_refl N)
  refine le_trans (le_congr (.eqRefl _) (congrMul (.eqRefl _) (length_ones N z)) cs) ?_
  exact le_congr (.eqRefl _) (by ipra_ring) e

#print axioms quadratic_budget
#print axioms energy_budget
#print axioms dyadic_budget
#print axioms row_cauchy_closed
end GRHPort.FiniteCauchy
