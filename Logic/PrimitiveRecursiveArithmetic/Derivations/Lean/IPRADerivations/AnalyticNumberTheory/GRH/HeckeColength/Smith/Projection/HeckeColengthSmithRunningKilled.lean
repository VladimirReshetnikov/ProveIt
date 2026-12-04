import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithKilledColumns
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceAlignmentThrough

/-! Every original column missing from the actual next address tape
is zero in the next projection if earlier missing columns were zero. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithRunningKilled

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithActiveColumnSearch (activeColumnIndex)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix smithBasisPivotColumn)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithColumnHistory (smithColumnLive)
open HeckeColengthSmithColumnTrace (smith_column_prefix_succ_partition)
open HeckeColengthSmithElimination (smithElimination smithState smithStateField)
open HeckeColengthSmithEliminationDeterminant (smithStateDeterminant smithDeterminantPaid)
open HeckeColengthSmithEliminationWidth (smith_elimination_width smith_elimination_width_succ)
open HeckeColengthSmithKilledColumns
  (smithZeroColumn monic_smith_retain_killed_column_at monic_smith_new_killed_column_at)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smith_matrix_minimum_position)
open HeckeColengthSmithNextSourceReadback (smith_pivot_ordinals_at_width smith_next_basis_readback)
open HeckeColengthSmithPaidStage (monic_smith_paid_stage_guards)
open HeckeColengthSmithRowMatrix (smithRowMatrix)
open HeckeColengthSmithSourceAlignment
  (activeColumnsAgree activeColumnsAgreeBit active_columns_agree_reflect active_columns_agree_at)
open HeckeColengthSmithSourceAlignmentThrough (monic_smith_paid_source_alignment)
open HeckeColengthSmithSourceColumns (smithColumnPrefix smithEmittedColumn)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 960000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- An original address missing after the actual pivot has zero next
projection in every live residue coordinate. The literal earlier projection
is used both when the address was already missing and when newly removed. -/
theorem monic_smith_paid_running_killed_step_at (p D S A n U H W t i j l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (live : Γ ⊢[PRAAx] lt t n)
    (hj : Γ ⊢[PRAAx] lt j n) :
    let cap := succ H
    let q := pw p cap
    let F := prescribedMonicWord p cap D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let state := smithElimination P C p cap A n U t
    let w := smithStateField state 1
    let m := pred w
    let B := smithBasisPrefix P C p cap A n U t
    let proj := residueMatrixProductRect P C B A n n
    let nextB := smithBasisPrefix P C p cap A n U (succ t)
    let nextProj := residueMatrixProductRect P C nextB A n n
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] neg (smithColumnLive P C p cap A n U t j) ⟶ smithZeroColumn d proj (succ m) j) →
    (Γ ⊢[PRAAx] neg (smithColumnLive P C p cap A n U (succ t) j)) →
    (Γ ⊢[PRAAx] lt i m) → (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (cell nextProj i j) l ≐ zero) := by
  intro cap q F C P Q d state w m B proj nextB nextProj input paid prior absent hi hl
  let M := smithStateField state 0
  let cols := smithColumnPrefix P C p cap A n U t
  let h := succ m
  let a := quo (minimumValuationPosition p cap d (smithMatrixCells M h) (h*h)) d
  let r := quo a h
  let c := rem a h
  let L := smithRowMatrix P C M r c h
  let x := smithEmittedColumn P C p cap A n U t
  let previous := activeColumnIndex cols w j
  have expand := smith_elimination_width_succ P C p cap A n U t live
  have wBound : Γ ⊢[PRAAx] le w n :=
    le_congr (smith_elimination_width P C p cap A n U t).eqSymm (.eqRefl n) (monus_le n t)
  have bound : Γ ⊢[PRAAx] le h n := le_congr expand (.eqRefl n) wBound
  have hq : Γ ⊢[PRAAx] le two q := le_trans (prime_of_test hpc).andE₁ (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have fieldsPackets := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hd := le_congr (.eqRefl one) fieldsPackets.andE₂.andE₁.eqSymm hD
  have mapped := smith_next_basis_readback P C p cap A n U t expand
  have pivot := (smith_pivot_ordinals_at_width P p cap state h expand).andE₂
  have origin : Γ ⊢[PRAAx] x ≐ entry cols c := entry_congr (.eqRefl cols) pivot
  have always := monic_smith_paid_source_alignment p D S A n U H W t hpc hD found (le_of_lt live) input paid
  have read : Γ ⊢[PRAAx] activeColumnsAgree Q d M proj cols h := by
    have bit := (active_columns_agree_reflect Q d M proj cols w).iffMpr always
    have eq : Γ ⊢[PRAAx] activeColumnsAgreeBit Q d M proj cols h ≐ activeColumnsAgreeBit Q d M proj cols w := by
      ipra_congr (activeColumnsAgreeBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
        with [.eqRefl Q, .eqRefl d, .eqRefl M, .eqRefl proj, .eqRefl cols, expand.eqSymm]
    exact (active_columns_agree_reflect Q d M proj cols h).iffMp (eq.eqTrans bit)
  have guards := monic_smith_paid_stage_guards p D S A n U H W t hpc hD found live input paid
  have part := smith_column_prefix_succ_partition P C p cap A n U t j hd live
  refine .orE (lt_or_le previous w) ?_ ?_
  · let Δ := lt previous w :: Γ
    have active : Δ ⊢[PRAAx] lt previous w := Prf.hyp0
    have still : Δ ⊢[PRAAx] j ≐ x := by
      refine .orE (eq_or_ne j x) Prf.hyp0 ?_
      exact .botE _ (absent.wk.wk.impE (part.wk.wk.iffMpr (.andI active.wk Prf.hyp0)))
    have origAddress := still.eqTrans origin.wk
    have origLive := lt_congr origAddress (.eqRefl n) hj.wk
    have hc := (smith_matrix_minimum_position (Γ := Δ) p cap d M h hd.wk (Order.succ_le_succ (zero_le m))).andE₂.andE₁
    have newly := monic_smith_new_killed_column_at p D S M B A cols m n H i l hpc.wk hD.wk found.wk bound.wk hi.wk
      guards.wk.andE₂ guards.wk.andE₁ origLive (active_columns_agree_at Q d M proj cols h c read.wk hc) hl.wk
    unfold nextProj
    refine (?_ : Δ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C nextB A n n) i j) l ≐ _).eqTrans newly
    ipra_congr (entry (cell (residueMatrixProductRect (var 0) (var 1) (var 2) (var 3) (var 4) (var 4))
      (var 5) (var 6)) (var 7) : PTm 8)
      with [.eqRefl P, .eqRefl C, mapped.wk, .eqRefl A, .eqRefl n, .eqRefl i, origAddress, .eqRefl l]
  · let Δ := le w previous :: Γ
    have missed : Δ ⊢[PRAAx] neg (smithColumnLive P C p cap A n U t j) :=
      .impI (le_lt_absurd Fm.bot (Prf.hyp0.wk : (lt previous w :: Δ) ⊢[PRAAx] le w previous) Prf.hyp0)
    have zeroed := monic_smith_retain_killed_column_at q D F S L B A m n r i j l hq.wk hD.wk fit.wk
      bound.wk hi.wk hj.wk hl.wk (prior.wk.impE missed)
    unfold nextProj
    refine (?_ : Δ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C nextB A n n) i j) l ≐ _).eqTrans zeroed
    ipra_congr (entry (cell (residueMatrixProductRect (var 0) (var 1) (var 2) (var 3) (var 4) (var 4))
      (var 5) (var 6)) (var 7) : PTm 8)
      with [.eqRefl P, .eqRefl C, mapped.wk, .eqRefl A, .eqRefl n, .eqRefl i, .eqRefl j, .eqRefl l]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithRunningKilled
