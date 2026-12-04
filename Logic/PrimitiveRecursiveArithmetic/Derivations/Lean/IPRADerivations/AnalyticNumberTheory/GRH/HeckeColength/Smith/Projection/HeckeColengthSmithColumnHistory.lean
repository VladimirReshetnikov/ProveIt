import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithColumnTrace

/-! Survivors at a computed stage were already present at every earlier
stage, so a deleted original column can never re-enter the active tape. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnHistory

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (width)
open HeckeColengthSmithActiveColumnSearch
  (activeColumnIndex subst_activeColumnIndex active_column_found active_column_of_address)
open HeckeColengthSmithColumnTrace
  (smith_pivot_column_live smith_column_prefix_succ_partition smith_emitted_column_deleted)
open HeckeColengthSmithBasisPrefix (smithBasisPivotColumn)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField)
open HeckeColengthSmithEliminationWidth (smith_elimination_width smith_elimination_width_positive)
open HeckeColengthSmithSourceColumns
  (smithColumnPrefix subst_smithColumnPrefix smithEmittedColumn smith_column_prefix_zero_at)

set_option autoImplicit false
set_option maxHeartbeats 820000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The exact bounded lookup succeeds at this computed stage. -/
def smithColumnLive (P C p H A n U i original : PTm k) : Fm PTm k :=
  let state := smithElimination P C p H A n U i
  let columns := smithColumnPrefix P C p H A n U i
  let w := smithStateField state 1
  lt (activeColumnIndex columns w original) w

ipra_subst smithColumnLive [subst_lt, subst_activeColumnIndex, subst_smithColumnPrefix,
  subst_smithStateField, subst_smithElimination]

private theorem smith_column_live_congr (P C p H A n U : PTm k) {i j x y : PTm k}
    (stage : Γ ⊢[PRAAx] i ≐ j) (address : Γ ⊢[PRAAx] x ≐ y)
    (live : Γ ⊢[PRAAx] smithColumnLive P C p H A n U i x) :
    Γ ⊢[PRAAx] smithColumnLive P C p H A n U j y := by
  let C₀ := smithColumnPrefix P C p H A n U i
  let C₁ := smithColumnPrefix P C p H A n U j
  let w₀ := smithStateField (smithElimination P C p H A n U i) 1
  let w₁ := smithStateField (smithElimination P C p H A n U j) 1
  have tape : Γ ⊢[PRAAx] C₀ ≐ C₁ := by
    ipra_congr (smithColumnPrefix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl P, .eqRefl C, .eqRefl p, .eqRefl H, .eqRefl A, .eqRefl n, .eqRefl U, stage]
  have width : Γ ⊢[PRAAx] w₀ ≐ w₁ := by
    ipra_congr (smithStateField (smithElimination (var 0) (var 1) (var 2) (var 3)
      (var 4) (var 5) (var 6) (var 7)) 1 : PTm 8)
      with [.eqRefl P, .eqRefl C, .eqRefl p, .eqRefl H, .eqRefl A, .eqRefl n, .eqRefl U, stage]
      using [subst_smithStateField, subst_smithElimination]
  have look : Γ ⊢[PRAAx] activeColumnIndex C₀ w₀ x ≐ activeColumnIndex C₁ w₁ y := by
    ipra_congr (activeColumnIndex (var 0) (var 1) (var 2) : PTm 3)
      with [tape, width, address]
  exact lt_congr look width live

/-- Each current original address was still live at any specified earlier
stage of the same computed elimination. -/
theorem smith_column_live_earlier (P C p H A n U start N original : PTm k)
    (hD : Γ ⊢[PRAAx] le one (width P)) (bound : Γ ⊢[PRAAx] le N n)
    (earlier : Γ ⊢[PRAAx] le start N) (live : Γ ⊢[PRAAx] smithColumnLive P C p H A n U N original) :
    Γ ⊢[PRAAx] smithColumnLive P C p H A n U start original := by
  let P' := Syn.shift P
  let C' := Syn.shift C
  let p' := Syn.shift p
  let H' := Syn.shift H
  let A' := Syn.shift A
  let n' := Syn.shift n
  let U' := Syn.shift U
  let start' := Syn.shift start
  let x' := Syn.shift original
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := le start' t ⟶
    smithColumnLive P' C' p' H' A' n' U' t x' ⟶ smithColumnLive P' C' p' H' A' n' U' start' x'
  have result : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N (by exact ⟨trivial, ⟨trivial, trivial⟩⟩) ?_ ?_
    · have ini : Γ ⊢[PRAAx] le start zero ⟶ smithColumnLive P C p H A n U zero original ⟶
          smithColumnLive P C p H A n U start original := by
        refine .impI (.impI ?_)
        let Δ := smithColumnLive P C p H A n U zero original :: le start zero :: Γ
        have eq : Δ ⊢[PRAAx] zero ≐ start := le_antisymm (zero_le start) Prf.hyp0.wk
        exact smith_column_live_congr P C p H A n U eq (.eqRefl original) Prf.hyp0
      simpa only [I, t, P', C', p', H', A', n', U', start', x', Fm.subst_imp, subst_le, subst_smithColumnLive,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] using ini
    · refine .impI ?_
      let Δ := lt t (Syn.shift N) :: I :: Γ.map Fm.shift
      have idx : Δ ⊢[PRAAx] lt t n' := lt_of_lt_of_le Prf.hyp0 (Order.shift_le bound).wk.wk
      have d : Δ ⊢[PRAAx] le one (width P') := by
        simpa only [P', width, Syn.shift, subst_fstT, subst_sndT] using (Order.shift_one_le hD).wk.wk
      have give : Δ ⊢[PRAAx] le start' (succ t) ⟶ smithColumnLive P' C' p' H' A' n' U' (succ t) x' ⟶
          smithColumnLive P' C' p' H' A' n' U' start' x' := by
        refine .impI (.impI ?_)
        let Λ := smithColumnLive P' C' p' H' A' n' U' (succ t) x' :: le start' (succ t) :: Δ
        have live' : Λ ⊢[PRAAx] smithColumnLive P' C' p' H' A' n' U' (succ t) x' := Prf.hyp0
        refine .orE (lt_or_eq_of_le (Prf.hyp0.wk : Λ ⊢[PRAAx] le start' (succ t))) ?_ ?_
        · let Ξ := lt start' (succ t) :: Λ
          have before := (smith_column_prefix_succ_partition (Γ := Ξ) P' C' p' H' A' n' U' t x' d.wk.wk.wk
            idx.wk.wk.wk).iffMp live'.wk
          have hyp : Ξ ⊢[PRAAx] I := (Prf.hyp0.wk : Δ ⊢[PRAAx] I).wk.wk.wk
          exact (hyp.impE (Order.le_of_lt_succ Prf.hyp0)).impE before.andE₁
        · exact smith_column_live_congr P' C' p' H' A' n' U' Prf.hyp0.eqSymm (.eqRefl x') live'.wk
      simpa only [I, t, P', C', p', H', A', n', U', start', x', Fm.subst_imp, subst_le, subst_smithColumnLive,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, ConciseIPRA.PTm.subst_succ] using give
  have out : Γ ⊢[PRAAx] le start N ⟶ smithColumnLive P C p H A n U N original ⟶
      smithColumnLive P C p H A n U start original := by
    simpa only [I, t, P', C', p', H', A', n', U', start', x', Fm.subst_imp, subst_le, subst_smithColumnLive,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using result
  exact (out.impE earlier).impE live

/-- Every currently addressed original column lies inside the original
ambient matrix width. -/
theorem smith_column_live_in_original (P C p H A n U N original : PTm k)
    (hD : Γ ⊢[PRAAx] le one (width P)) (bound : Γ ⊢[PRAAx] le N n)
    (live : Γ ⊢[PRAAx] smithColumnLive P C p H A n U N original) :
    Γ ⊢[PRAAx] lt original n := by
  let cols := smithColumnPrefix P C p H A n U zero
  let w := smithStateField (smithElimination P C p H A n U zero) 1
  let i := activeColumnIndex cols w original
  have w₀ := (smith_elimination_width (Γ := Γ) P C p H A n U zero).eqTrans (monus_zero n)
  have hit := smith_column_live_earlier P C p H A n U zero N original hD bound (zero_le N) live
  have hi := lt_congr (.eqRefl i) w₀ hit
  have read := active_column_found cols w original hit
  have address := (smith_column_prefix_zero_at P C p H A n U i hi).eqSymm.eqTrans read
  exact lt_congr address (.eqRefl n) hi

/-- A missing address remains absent at every later computed stage. -/
theorem smith_column_miss_persistent (P C p H A n U start N original : PTm k)
    (hD : Γ ⊢[PRAAx] le one (width P)) (bound : Γ ⊢[PRAAx] le N n)
    (earlier : Γ ⊢[PRAAx] le start N)
    (absent : Γ ⊢[PRAAx] neg (smithColumnLive P C p H A n U start original)) :
    Γ ⊢[PRAAx] neg (smithColumnLive P C p H A n U N original) :=
  .impI (absent.wk.impE
    (smith_column_live_earlier P C p H A n U start N original hD.wk bound.wk earlier.wk Prf.hyp0))

/-- The exact emitted source columns identify different original addresses
at different live stages. -/
theorem smith_emitted_columns_distinct (P C p H A n U i j : PTm k)
    (hD : Γ ⊢[PRAAx] le one (width P)) (hij : Γ ⊢[PRAAx] lt i j) (live : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] neg (smithEmittedColumn P C p H A n U i ≐ smithEmittedColumn P C p H A n U j) := by
  let state := smithElimination P C p H A n U j
  let columns := smithColumnPrefix P C p H A n U j
  let w := smithStateField state 1
  let c := smithBasisPivotColumn P p H state
  let x := smithEmittedColumn P C p H A n U i
  let y := smithEmittedColumn P C p H A n U j
  have first := smith_emitted_column_deleted P C p H A n U i hD (lt_of_lt_of_le hij (le_of_lt live))
  have dead := smith_column_miss_persistent P C p H A n U (succ i) j x hD (le_of_lt live) hij first
  have cLive := smith_pivot_column_live P p H state hD (smith_elimination_width_positive P C p H A n U j live)
  have second : Γ ⊢[PRAAx] smithColumnLive P C p H A n U j y :=
    active_column_of_address columns w y c cLive (.eqRefl _)
  exact .impI (dead.wk.impE (smith_column_live_congr P C p H A n U (.eqRefl j) Prf.hyp0.eqSymm second.wk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnHistory
