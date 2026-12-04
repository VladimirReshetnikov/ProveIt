import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisTransport
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithColumnHistory
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNextSourceReadback
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceAlignment

/-! One step of the exact bounded Smith computation carries the previous
active-column comparison to the next original-source projection. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithRunningAlignment

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_bound)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithActiveColumnSearch (active_column_of_address)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix)
open HeckeColengthSmithBasisTransport (monic_smith_basis_source_step_at)
open HeckeColengthSmithColumnHistory (smithColumnLive smith_column_live_in_original)
open HeckeColengthSmithElimination (smithElimination smithStateField)
open HeckeColengthSmithEliminationWidth (smith_elimination_width smith_elimination_width_succ)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum)
open HeckeColengthSmithNextSourceReadback
  (smith_next_basis_readback smith_next_column_readback smith_next_matrix_readback)
open HeckeColengthSmithSourceAlignment (activeColumnsAgree active_columns_agree_at)
open HeckeColengthSmithSourceColumns (smithColumnPrefix)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- This is the literal next packed matrix cell and the actual next
basis product with the original matrix at the literal next original
column. All addresses, including the ambient column bound, are those
of the running computation. -/
theorem monic_smith_running_alignment_step_at (p D S A n U H t i j l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (live : Γ ⊢[PRAAx] lt t n) :
    let cap := succ H
    let q := pw p cap
    let F := prescribedMonicWord p cap D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let state := smithElimination P C p cap A n U t
    let M := smithStateField state 0
    let m := pred (smithStateField state 1)
    let w := succ m
    let cols := smithColumnPrefix P C p cap A n U t
    let B := smithBasisPrefix P C p cap A n U t
    let orig := residueMatrixProductRect P C B A n n
    let nextM := smithStateField (smithElimination P C p cap A n U (succ t)) 0
    let nextCols := smithColumnPrefix P C p cap A n U (succ t)
    let nextB := smithBasisPrefix P C p cap A n U (succ t)
    let nextOrig := residueMatrixProductRect P C nextB A n n
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p cap d M w) cap) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one (smithMatrixCells M w) (w*w)) →
    (Γ ⊢[PRAAx] activeColumnsAgree Q d M orig cols w) →
    (Γ ⊢[PRAAx] lt i m) → (Γ ⊢[PRAAx] lt j m) → (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (cell nextM i j) l ≐ entry (cell nextOrig i (entry nextCols j)) l) := by
  intro cap q F C P Q d state M m w cols B orig nextM nextCols nextB nextOrig strict canon agree hi hj hl
  let oldWidth := smithStateField state 1
  let a := quo (minimumValuationPosition p cap d (smithMatrixCells M w) (w*w)) d
  let c := rem a w
  let j' := slot c j
  let src := entry cols j'
  have expand := smith_elimination_width_succ P C p cap A n U t live
  have oldBound : Γ ⊢[PRAAx] le oldWidth n :=
    le_congr (smith_elimination_width P C p cap A n U t).eqSymm (.eqRefl n) (monus_le n t)
  have hjOld : Γ ⊢[PRAAx] lt j' w := slot_bound m c j hj
  have hslot := lt_congr (.eqRefl j') expand.eqSymm hjOld
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have dPos := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have hit : Γ ⊢[PRAAx] smithColumnLive P C p cap A n U t src :=
    active_column_of_address cols oldWidth src j' hslot (.eqRefl _)
  have good := smith_column_live_in_original P C p cap A n U t src dPos (le_of_lt live) hit
  have bound := le_congr expand (.eqRefl n) oldBound
  have track := monic_smith_basis_source_step_at p D S M B A cols m n H i j l hpc hD found bound hi hj
    strict canon good (active_columns_agree_at Q d M orig cols w j' agree hjOld) hl
  have nextBasis := smith_next_basis_readback P C p cap A n U t expand
  have nextAddress := smith_next_column_readback P C p cap A n U t j expand hj
  have left := entry_congr (entry_congr (entry_congr
    (smith_next_matrix_readback (Γ := Γ) P C p cap A n U t) (.eqRefl i)) (.eqRefl j)) (.eqRefl l)
  refine left.eqTrans (track.eqTrans ?_)
  unfold nextOrig
  ipra_congr (entry (cell (residueMatrixProductRect (var 0) (var 1) (var 2) (var 3) (var 4) (var 4))
    (var 5) (var 6)) (var 7) : PTm 8)
    with [.eqRefl P, .eqRefl C, nextBasis.eqSymm, .eqRefl A, .eqRefl n, .eqRefl i, nextAddress.eqSymm, .eqRefl l]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithRunningAlignment
