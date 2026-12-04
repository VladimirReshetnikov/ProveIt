import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithActiveColumnSearch
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithColumnOrder

/-! The bounded lookup loses exactly the current pivot's original column,
with every other original address retaining its membership status. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnTrace

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_bound slot_different)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (width)
open HeckeColengthSmithActiveColumnSearch
  (activeColumnIndex subst_activeColumnIndex active_column_found active_column_of_address
    active_column_before_delete active_column_after_other_delete)
open HeckeColengthSmithBasisPrefix (smithBasisPivotColumn)
open HeckeColengthSmithColumnOrder (strictColumns strict_columns_injective smith_column_prefix_ordered)
open HeckeColengthSmithElimination (smithElimination smithStateField)
open HeckeColengthSmithEliminationWidth
  (smith_elimination_width smith_elimination_width_positive smith_elimination_width_succ)
open HeckeColengthSmithMatrixMinimum (smith_matrix_minimum_position)
open HeckeColengthSmithSourceColumns
  (smithColumnAdvance smithColumnPrefix smithEmittedColumn smith_column_advance_at smith_column_prefix_succ)

set_option autoImplicit false
set_option maxHeartbeats 780000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem column_index_congr {X Y w w' original : PTm k}
    (columns : Γ ⊢[PRAAx] X ≐ Y) (size : Γ ⊢[PRAAx] w ≐ w') :
    Γ ⊢[PRAAx] activeColumnIndex X w original ≐ activeColumnIndex Y w' original := by
  ipra_congr (activeColumnIndex (var 0) (var 1) (var 2) : PTm 3)
    with [columns, size, .eqRefl original]

/-- The bounded global location is always a live column whenever the
actual active matrix and the residue basis have positive width. -/
theorem smith_pivot_column_live (P p H state : PTm k)
    (hD : Γ ⊢[PRAAx] le one (width P)) (size : Γ ⊢[PRAAx] le one (smithStateField state 1)) :
    Γ ⊢[PRAAx] lt (smithBasisPivotColumn P p H state) (smithStateField state 1) :=
  (smith_matrix_minimum_position p H (width P) (smithStateField state 0) (smithStateField state 1)
    hD size).andE₂.andE₁

/-- For the exact current source choice, survival means that the
address was present and was different from the original pivot address. -/
theorem smith_column_advance_partition (P p H state columns original : PTm k)
    (width : Γ ⊢[PRAAx] smithStateField state 1 ≐ succ (pred (smithStateField state 1)))
    (pivotLive : Γ ⊢[PRAAx] lt (smithBasisPivotColumn P p H state) (smithStateField state 1))
    (order : Γ ⊢[PRAAx] strictColumns columns (smithStateField state 1)) :
    let w := smithStateField state 1
    let m := pred w
    let c := smithBasisPivotColumn P p H state
    let after := smithColumnAdvance P p H state columns
    Γ ⊢[PRAAx] Fm.iff (lt (activeColumnIndex after m original) m)
      (lt (activeColumnIndex columns w original) w ⋏ neg (original ≐ entry columns c)) := by
  intro w m c after
  let j := activeColumnIndex after m original
  let i := activeColumnIndex columns w original
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ := lt j m :: Γ
    have live : Δ ⊢[PRAAx] lt j m := Prf.hyp0
    refine .andI (active_column_before_delete P p H state columns original live width.wk) (.impI ?_)
    let Λ := (original ≐ entry columns c) :: Δ
    have selected : Λ ⊢[PRAAx] original ≐ entry columns c := Prf.hyp0
    have read := smith_column_advance_at (Γ := Λ) P p H state columns j live.wk
    have oldLive : Λ ⊢[PRAAx] lt (slot c j) w := lt_congr (.eqRefl (slot c j)) width.wk.wk.eqSymm (slot_bound m c j live.wk)
    have find := active_column_found (Γ := Λ) after m original live.wk
    have equal := strict_columns_injective (Γ := Λ) columns w (slot c j) c order.wk.wk oldLive pivotLive.wk.wk
      (read.eqSymm.eqTrans (find.eqTrans selected))
    exact (slot_different c j).impE equal
  · let Δ := (lt i w ⋏ neg (original ≐ entry columns c)) :: Γ
    have facts : Δ ⊢[PRAAx] lt i w ⋏ neg (original ≐ entry columns c) := Prf.hyp0
    have read := active_column_found columns w original facts.andE₁
    have different : Δ ⊢[PRAAx] neg (i ≐ c) := .impI
      (facts.wk.andE₂.impE (read.wk.eqSymm.eqTrans (entry_congr (.eqRefl columns) Prf.hyp0)))
    exact active_column_after_other_delete P p H state columns original i width.wk pivotLive.wk
      facts.andE₁ different read

/-- Recover the exact global pivot slot by looking up the emitted
original column on the literal pre-deletion address tape. -/
theorem smith_emitted_column_index (P C p H A n U i : PTm k)
    (hD : Γ ⊢[PRAAx] le one (width P)) (live : Γ ⊢[PRAAx] lt i n) :
    let state := smithElimination P C p H A n U i
    let columns := smithColumnPrefix P C p H A n U i
    let w := smithStateField state 1
    Γ ⊢[PRAAx] activeColumnIndex columns w (smithEmittedColumn P C p H A n U i) ≐
      smithBasisPivotColumn P p H state := by
  intro state columns w
  let c := smithBasisPivotColumn P p H state
  let original := smithEmittedColumn P C p H A n U i
  let found := activeColumnIndex columns w original
  have cLive := smith_pivot_column_live P p H state hD (smith_elimination_width_positive P C p H A n U i live)
  have first := active_column_of_address columns w original c cLive (.eqRefl _)
  exact strict_columns_injective columns w found c
    (smith_column_prefix_ordered P C p H A n U i (le_of_lt live)) first cLive
    (active_column_found columns w original first)

/-- The implementation's full next stage preserves lookup membership
exactly for the previously active addresses other than its emitted pivot. -/
theorem smith_column_prefix_succ_partition (P C p H A n U i original : PTm k)
    (hD : Γ ⊢[PRAAx] le one (width P)) (live : Γ ⊢[PRAAx] lt i n) :
    let state := smithElimination P C p H A n U i
    let next := smithElimination P C p H A n U (succ i)
    let columns := smithColumnPrefix P C p H A n U i
    let nextColumns := smithColumnPrefix P C p H A n U (succ i)
    let w := smithStateField state 1
    let w' := smithStateField next 1
    Γ ⊢[PRAAx] Fm.iff (lt (activeColumnIndex nextColumns w' original) w')
      (lt (activeColumnIndex columns w original) w ⋏ neg (original ≐ smithEmittedColumn P C p H A n U i)) := by
  intro state next columns nextColumns w w'
  let m := pred w
  let after := smithColumnAdvance P p H state columns
  let c := smithBasisPivotColumn P p H state
  let before := lt (activeColumnIndex columns w original) w ⋏ neg (original ≐ entry columns c)
  have widths : Γ ⊢[PRAAx] w' ≐ m :=
    (smith_elimination_width P C p H A n U (succ i)).eqTrans
      ((monus_succ n i).eqTrans (congrPred (smith_elimination_width P C p H A n U i).eqSymm))
  have cLive := smith_pivot_column_live P p H state hD (smith_elimination_width_positive P C p H A n U i live)
  have partition := smith_column_advance_partition P p H state columns original
    (smith_elimination_width_succ P C p H A n U i live) cLive
    (smith_column_prefix_ordered P C p H A n U i (le_of_lt live))
  have eq : Γ ⊢[PRAAx] activeColumnIndex nextColumns w' original ≐ activeColumnIndex after m original :=
    column_index_congr (smith_column_prefix_succ P C p H A n U i) widths
  exact .andI (.impI (partition.wk.iffMp (lt_congr eq.wk widths.wk Prf.hyp0)))
    (.impI (lt_congr eq.eqSymm.wk widths.eqSymm.wk (partition.wk.iffMpr (Prf.hyp0 : before :: Γ ⊢[PRAAx] before))))

/-- The actual emitted original address is absent immediately after its
pivot step, even when the retained width is zero. -/
theorem smith_emitted_column_deleted (P C p H A n U i : PTm k)
    (hD : Γ ⊢[PRAAx] le one (width P)) (live : Γ ⊢[PRAAx] lt i n) :
    let nextColumns := smithColumnPrefix P C p H A n U (succ i)
    let w := smithStateField (smithElimination P C p H A n U (succ i)) 1
    let original := smithEmittedColumn P C p H A n U i
    Γ ⊢[PRAAx] neg (lt (activeColumnIndex nextColumns w original) w) := by
  intro nextColumns w original
  refine .impI ?_
  have facts := (smith_column_prefix_succ_partition P C p H A n U i original hD.wk live.wk).iffMp Prf.hyp0
  exact facts.andE₂.impE (.eqRefl original)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnTrace
