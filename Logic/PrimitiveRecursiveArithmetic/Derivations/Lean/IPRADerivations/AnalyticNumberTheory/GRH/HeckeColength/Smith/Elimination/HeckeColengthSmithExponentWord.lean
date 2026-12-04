import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationWidth

/-! Emit the exponents of the same computed states and identify their
literal sum with the running register. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithExponentWord

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open HeckeColengthPackedMinor (width)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField
  smith_state_field_at smith_elimination_zero smith_elimination_succ)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open HeckeColengthSmithMatrixMinimum (smithMatrixMinimum subst_smithMatrixMinimum)

set_option autoImplicit false
set_option maxHeartbeats 810000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The exponent emitted at a position is the minimum on the actual
matrix computed by the preceding elimination steps. -/
def smithEmittedExponent (P C p H A n U i : PTm k) : PTm k :=
  let state := smithElimination P C p H A n U i
  smithMatrixMinimum p H (width P) (smithStateField state 0) (smithStateField state 1)
ipra_subst smithEmittedExponent [subst_smithElimination, subst_smithMatrixMinimum, subst_smithStateField,
  width, subst_fstT, subst_sndT]

private def emitsData (P C p H A n U : PTm k) : PTm k := pairVector 6 ![P,C,p,H,A,n,U]
ipra_subst emitsData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 7) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 6 x i

private theorem field_at (P C p H A n U : PTm k) (i : Fin 7) :
    Γ ⊢[PRAAx] field (emitsData P C p H A n U) i ≐ ![P,C,p,H,A,n,U] i :=
  pairVectorField_eq 6 ![P,C,p,H,A,n,U] (.eqRefl _) i

private def emitsBody : PTm 2 :=
  let x := var 1
  smithEmittedExponent (field x 0) (field x 1) (field x 2) (field x 3)
    (field x 4) (field x 5) (field x 6) (var 0)

private theorem emits_body_at (P C p H A n U i : PTm k) :
    Γ ⊢[PRAAx] inst2 emitsBody i (emitsData P C p H A n U) ≐ smithEmittedExponent P C p H A n U i := by
  simp only [emitsBody, inst2, subst_smithEmittedExponent, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (smithEmittedExponent (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [field_at P C p H A n U 0, field_at P C p H A n U 1, field_at P C p H A n U 2,
      field_at P C p H A n U 3, field_at P C p H A n U 4, field_at P C p H A n U 5,
      field_at P C p H A n U 6, .eqRefl i]

/-- Pack the exponents in their computed elimination order. -/
def smithExponentWord (P C p H A n U : PTm k) : PTm k :=
  sequence emitsBody n (emitsData P C p H A n U)
ipra_subst smithExponentWord [subst_sequence, subst_emitsData]

/-- Each emitted digit is the minimum of the same running matrix. -/
theorem smith_exponent_word_at (P C p H A n U i : PTm k) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] entry (smithExponentWord P C p H A n U) i ≐ smithEmittedExponent P C p H A n U i :=
  (sequence_decode emitsBody hi).eqTrans (emits_body_at P C p H A n U i)

/-- Sum the same emitted basis exponents over the requested prefix. -/
def smithExponentPrefixSum (P C p H A n U N : PTm k) : PTm k :=
  ap2 (sumF emitsBody) N (emitsData P C p H A n U)
ipra_subst smithExponentPrefixSum [subst_ap2, subst_emitsData]

private theorem exponent_field_congr {X Y : PTm k} (eq : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] smithStateField X 2 ≐ smithStateField Y 2 := by
  ipra_congr (smithStateField (var 0) 2 : PTm 1) with [eq] using [subst_smithStateField]

private theorem smith_exponent_register_succ (P C p H A n U i : PTm k) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] smithStateField (smithElimination P C p H A n U (succ i)) 2 ≐
      smithStateField (smithElimination P C p H A n U i) 2 + smithEmittedExponent P C p H A n U i := by
  let state := smithElimination P C p H A n U i
  let M := smithStateField state 0
  let w := smithStateField state 1
  let e := smithStateField state 2
  let V := smithStateField state 3
  let m := pred w
  let D := width P
  have widthEq := smith_elimination_width (Γ := Γ) P C p H A n U i
  have positive : Γ ⊢[PRAAx] le one w :=
    le_congr (.eqRefl one) (widthEq.eqTrans (Common.monus_succ_of_lt hi)).eqSymm
      (Order.succ_le_succ (zero_le (monus n (succ i))))
  have next := exponent_field_congr (smith_elimination_succ (Γ := Γ) P C p H A n U i)
  have read : Γ ⊢[PRAAx] smithStateField (HeckeColengthSmithElimination.smithAdvance P C p H M m e V) 2 ≐
      e+smithMatrixMinimum p H D M (succ m) := smith_state_field_at _ m _ _ 2
  have minimum : Γ ⊢[PRAAx] smithMatrixMinimum p H D M (succ m) ≐ smithEmittedExponent P C p H A n U i := by
    change Γ ⊢[PRAAx] smithMatrixMinimum p H D M (succ m) ≐ smithMatrixMinimum p H D M w
    ipra_congr (smithMatrixMinimum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl H, .eqRefl D, .eqRefl M, (Common.pos_of_one_le positive).eqSymm]
  exact next.eqTrans (read.eqTrans (congrAdd (.eqRefl e) minimum))

/-- The exact exponent register is the sum of the emitted word over
the live prefix, including the full original width. -/
theorem smith_emitted_sum_eq_register (P C p H A n U N : PTm k)
    (hN : Γ ⊢[PRAAx] le N n) :
    Γ ⊢[PRAAx] smithStateField (smithElimination P C p H A n U N) 2 ≐ smithExponentPrefixSum P C p H A n U N := by
  let P' := Syn.shift P
  let C' := Syn.shift C
  let p' := Syn.shift p
  let H' := Syn.shift H
  let A' := Syn.shift A
  let n' := Syn.shift n
  let U' := Syn.shift U
  let i : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := smithStateField (smithElimination P' C' p' H' A' n' U' i) 2 ≐
    smithExponentPrefixSum P' C' p' H' A' n' U' i
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have initial : Γ ⊢[PRAAx] smithStateField (smithElimination P C p H A n U zero) 2 ≐
          smithExponentPrefixSum P C p H A n U zero :=
        (exponent_field_congr (smith_elimination_zero P C p H A n U)).eqTrans
          ((smith_state_field_at A n zero U 2).eqTrans (sum_zero emitsBody (emitsData P C p H A n U)).eqSymm)
      simpa only [I, P', C', p', H', A', n', U', i, Fm.subst_eq, subst_smithElimination, subst_smithStateField,
        subst_smithExponentPrefixSum, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using initial
    · refine .impI ?_
      let Δ := lt i (Syn.shift N) :: I :: Γ.map Fm.shift
      have hi := lt_of_lt_of_le (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift N)) (Order.shift_le hN).wk.wk
      have current : Δ ⊢[PRAAx] I := Prf.hyp0.wk
      have advance := smith_exponent_register_succ P' C' p' H' A' n' U' i hi
      have read : Δ ⊢[PRAAx] smithExponentPrefixSum P' C' p' H' A' n' U' (succ i) ≐
          smithExponentPrefixSum P' C' p' H' A' n' U' i + smithEmittedExponent P' C' p' H' A' n' U' i :=
        (sum_succ emitsBody i (emitsData P' C' p' H' A' n' U')).eqTrans
          (congrAdd (.eqRefl _) (emits_body_at P' C' p' H' A' n' U' i))
      have next := advance.eqTrans ((congrAdd current (.eqRefl _)).eqTrans read.eqSymm)
      simpa only [Δ, I, P', C', p', H', A', n', U', i, Fm.subst_eq, subst_smithElimination, subst_smithStateField,
        subst_smithExponentPrefixSum, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using next
  simpa only [I, P', C', p', H', A', n', U', i, Fm.subst_eq, subst_smithElimination, subst_smithStateField,
    subst_smithExponentPrefixSum, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using upto

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithExponentWord
