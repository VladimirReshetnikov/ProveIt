import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithCanonicalBit
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationWidth

/-! Every computed live iteration retains the original canonical guard. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationCanonical

open_ipra exports
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit smith_canonical_bit_reflect)
open HeckeColengthSmithClearing (smithCrossClear)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor)
open HeckeColengthSmithElimination (smithAdvance smithElimination subst_smithElimination
  smithStateField subst_smithStateField smith_state_field_at smith_elimination_zero smith_elimination_succ)
open HeckeColengthSmithEliminationWidth (smith_advance_width smith_elimination_width_succ)
open HeckeColengthSmithGuards (smith_next_matrix_reduced)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 830000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The reflected canonical test on the actual running matrix and width. -/
def stateCanonicalBit (P state : PTm k) : PTm k :=
  smithCanonicalBit (modulus P) (width P) (smithStateField state 0) (smithStateField state 1)
ipra_subst stateCanonicalBit [subst_smithCanonicalBit, modulus, width, subst_fstT, subst_sndT, subst_smithStateField]

private theorem state_canonical_congr (P : PTm k) {X Y : PTm k} (eq : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] stateCanonicalBit P X ≐ stateCanonicalBit P Y := by
  ipra_congr (stateCanonicalBit (var 0) (var 1) : PTm 2) with [.eqRefl P, eq]

/-- Read a canonical state at an equal active width. -/
theorem state_canonical_at_width (P state w : PTm k)
    (hw : Γ ⊢[PRAAx] smithStateField state 1 ≐ w)
    (h : Γ ⊢[PRAAx] stateCanonicalBit P state ≐ one) :
    Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) (smithStateField state 0) w ≐ one := by
  have eq : Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) (smithStateField state 0) w ≐
      stateCanonicalBit P state := by
    unfold stateCanonicalBit
    ipra_congr (smithCanonicalBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _, .eqRefl _, .eqRefl _, hw.eqSymm]
  exact eq.eqTrans h

/-- A program step transfers the canonical matrix bit from its exact
initial matrix to the returned state. -/
theorem smith_advance_canonical (P C p H A m e V : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one (width P))
    (prec : Γ ⊢[PRAAx] modulus P ≐ pw p H)
    (input : Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A (succ m) ≐ one) :
    Γ ⊢[PRAAx] stateCanonicalBit P (smithAdvance P C p H A m e V) ≐ one := by
  let n := succ m
  let Q := modulus P
  let d := width P
  let Z := smithMatrixCells A n
  let s := minimumValuationPosition p H d Z (n*n)
  let a := quo s d
  let r := quo a n
  let c := rem a n
  let X := smithCrossClear P C A r c n
  let R := orderedResidueMinor X m r c
  let next := smithAdvance P C p H A m e V
  have fact := (smith_canonical_bit_reflect Q d A n).iffMp input
  have canon := (smith_canonical_bit_reflect Q d R m).iffMpr (smith_next_matrix_reduced P C p H A m hp hd prec fact)
  have mat : Γ ⊢[PRAAx] smithStateField next 0 ≐ R := smith_state_field_at R m _ _ 0
  have len : Γ ⊢[PRAAx] smithStateField next 1 ≐ m := smith_advance_width P C p H A m e V
  refine (?_ : Γ ⊢[PRAAx] stateCanonicalBit P next ≐ smithCanonicalBit Q d R m).eqTrans canon
  unfold stateCanonicalBit
  ipra_congr (smithCanonicalBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl Q, .eqRefl d, mat, len]

/-- The actual bounded iteration carries its previous canonical
certificate to every step within the original width. -/
theorem smith_elimination_canonical (P C p H A n U N : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one (width P))
    (prec : Γ ⊢[PRAAx] modulus P ≐ pw p H) (hN : Γ ⊢[PRAAx] le N n)
    (input : Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) :
    Γ ⊢[PRAAx] stateCanonicalBit P (smithElimination P C p H A n U N) ≐ one := by
  let P' := Syn.shift P
  let C' := Syn.shift C
  let p' := Syn.shift p
  let H' := Syn.shift H
  let A' := Syn.shift A
  let n' := Syn.shift n
  let U' := Syn.shift U
  let t : PTm (k+1) := var 0
  let state := smithElimination P' C' p' H' A' n' U' t
  let I : Fm PTm (k+1) := stateCanonicalBit P' state ≐ one
  have result : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have ini := state_canonical_congr P (smith_elimination_zero (Γ := Γ) P C p H A n U)
      have read : Γ ⊢[PRAAx] stateCanonicalBit P (HeckeColengthSmithElimination.smithState A n zero U) ≐
          smithCanonicalBit (modulus P) (width P) A n := by
        unfold stateCanonicalBit
        ipra_congr (smithCanonicalBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [.eqRefl (modulus P), .eqRefl (width P), smith_state_field_at A n zero U 0, smith_state_field_at A n zero U 1]
      simpa only [I, state, P', C', p', H', A', n', U', t, Fm.subst_eq, subst_stateCanonicalBit,
        subst_smithElimination, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using ini.eqTrans (read.eqTrans input)
    · refine .impI ?_
      let Δ := lt t (Syn.shift N) :: I :: Γ.map Fm.shift
      let Aq := smithStateField state 0
      let w := smithStateField state 1
      let m := pred w
      let e := smithStateField state 2
      let V := smithStateField state 3
      have bound : Δ ⊢[PRAAx] le (Syn.shift N) n' := (Order.shift_le hN).wk.wk
      have ltN := lt_of_lt_of_le (Prf.hyp0 : Δ ⊢[PRAAx] lt t (Syn.shift N)) bound
      have expand := smith_elimination_width_succ P' C' p' H' A' n' U' t ltN
      have hd' : Δ ⊢[PRAAx] le one (width P') := by
        simpa only [P', width, Syn.shift, subst_fstT, subst_sndT] using (Order.shift_one_le hd).wk.wk
      have prec' : Δ ⊢[PRAAx] modulus P' ≐ pw p' H' := by
        simpa only [P', p', H', modulus, pw, Fm.shift, Fm.subst_eq, Syn.shift, subst_fstT, subst_ap2] using prec.shift.wk.wk
      have old := state_canonical_at_width P' state (succ m) expand (Prf.hyp0.wk : Δ ⊢[PRAAx] I)
      have canon := smith_advance_canonical P' C' p' H' Aq m e V (Order.shift_one_le hp).wk.wk hd' prec' old
      have step := state_canonical_congr P' (smith_elimination_succ (Γ := Δ) P' C' p' H' A' n' U' t)
      simpa only [Δ, I, state, P', C', p', H', A', n', U', t, Fm.subst_eq, subst_stateCanonicalBit,
        subst_smithElimination, Syn.subst_var, Syn.repl_zero, subst_repl_shift, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using step.eqTrans canon
  simpa only [I, state, P', C', p', H', A', n', U', t, Fm.subst_eq, subst_stateCanonicalBit,
    subst_smithElimination, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationCanonical
