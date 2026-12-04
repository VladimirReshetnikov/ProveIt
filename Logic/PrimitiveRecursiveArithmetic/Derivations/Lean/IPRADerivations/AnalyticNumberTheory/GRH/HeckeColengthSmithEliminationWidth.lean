import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthSmithElimination

/-! The exact running width is the original width less the number of
live bounded elimination steps. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationWidth

open_ipra exports
open HeckeColengthPackedMinor (width)
open HeckeColengthSmithElimination (smithAdvance smithElimination subst_smithElimination
  smithStateField subst_smithStateField smith_state_field_at smith_elimination_zero smith_elimination_succ)

set_option autoImplicit false
set_option maxHeartbeats 710000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The step's width is precisely the width of the ordered deletion. -/
theorem smith_advance_width (P C p H A m e V : PTm k) :
    Γ ⊢[PRAAx] smithStateField (smithAdvance P C p H A m e V) 1 ≐ m :=
  smith_state_field_at _ m _ _ 1

private theorem state_field_congr {X Y : PTm k} (i : Fin 4) (eq : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] smithStateField X i ≐ smithStateField Y i := by
  ipra_congr (smithStateField (var 0) i : PTm 1) with [eq] using [subst_smithStateField]

/-- The state holds original width minus the bounded iteration count. -/
theorem smith_elimination_width (P C p H A n U N : PTm k) :
    Γ ⊢[PRAAx] smithStateField (smithElimination P C p H A n U N) 1 ≐ monus n N := by
  let P' := Syn.shift P
  let C' := Syn.shift C
  let p' := Syn.shift p
  let H' := Syn.shift H
  let A' := Syn.shift A
  let n' := Syn.shift n
  let U' := Syn.shift U
  let t : PTm (k+1) := var 0
  let state := smithElimination P' C' p' H' A' n' U' t
  let I : Fm PTm (k+1) := smithStateField state 1 ≐ monus n' t
  have bound : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have base := (state_field_congr 1 (smith_elimination_zero (Γ := Γ) P C p H A n U)).eqTrans
        ((smith_state_field_at A n zero U 1).eqTrans (monus_zero n).eqSymm)
      simpa only [I, state, P', C', p', H', A', n', U', t, Fm.subst_eq, subst_smithStateField,
        subst_smithElimination, PTm.subst_monus, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt t (Syn.shift N) :: I :: Γ.map Fm.shift
      have old : Δ ⊢[PRAAx] smithStateField state 1 ≐ monus n' t := Prf.hyp0.wk
      have step := state_field_congr 1 (smith_elimination_succ (Γ := Δ) P' C' p' H' A' n' U' t)
      have widthEq : Δ ⊢[PRAAx]
          smithStateField (smithElimination P' C' p' H' A' n' U' (succ t)) 1 ≐ pred (smithStateField state 1) :=
        step.eqTrans (smith_advance_width P' C' p' H' (smithStateField state 0)
          (pred (smithStateField state 1)) (smithStateField state 2) (smithStateField state 3))
      have goal := widthEq.eqTrans ((congrPred old).eqTrans (monus_succ n' t).eqSymm)
      simpa only [Δ, I, state, P', C', p', H', A', n', U', t, Fm.subst_eq, subst_smithStateField,
        subst_smithElimination, PTm.subst_monus, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using goal
  simpa only [I, state, P', C', p', H', A', n', U', t, Fm.subst_eq, subst_smithStateField,
    subst_smithElimination, PTm.subst_monus, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationWidth
