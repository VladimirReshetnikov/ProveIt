import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithEmittedProjection
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithKilledColumnThrough
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithExponentWord
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithProjectedPivot

/-! All original columns satisfy the computed prime-power restriction
on each emitted row of the fully reconstructed basis. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEmittedDivisibility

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
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_modulus_positive)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_two_width_assoc_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithActiveColumnSearch (activeColumnIndex active_column_found)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix smithEmittedBasis)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithColumnHistory (smithColumnLive)
open HeckeColengthSmithElimination (smithElimination smithState smithStateField)
open HeckeColengthSmithEliminationDeterminant (smithStateDeterminant smithDeterminantPaid)
open HeckeColengthSmithEliminationWidth (smith_elimination_width smith_elimination_width_succ)
open HeckeColengthSmithEmittedProjection (smith_emitted_projection_at)
open HeckeColengthSmithExponentWord (smithExponentWord smithEmittedExponent smith_exponent_word_at)
open HeckeColengthSmithKilledColumns (smith_left_product_zero_column_at)
open HeckeColengthSmithKilledColumnTest (smith_zero_column_reflect smith_zero_column_bit_at_width)
open HeckeColengthSmithKilledColumnThrough (monic_smith_paid_killed_column)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum smith_matrix_minimum_position)
open HeckeColengthSmithPaidStage (monic_smith_paid_stage_guards)
open HeckeColengthSmithProjectedPivot (monic_smith_projected_pivot_divides_at)
open HeckeColengthSmithRowMatrix (smithRowMatrix)
open HeckeColengthSmithSourceAlignment
  (activeColumnsAgree activeColumnsAgreeBit active_columns_agree_reflect active_columns_agree_at)
open HeckeColengthSmithSourceAlignmentThrough (monic_smith_paid_source_alignment)
open HeckeColengthSmithSourceColumns (smithColumnPrefix)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 960000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The exact same original selected matrix, multiplied by the actual
emitted basis, satisfies the exact computed exponent at every
original column and every live residue coordinate. -/
theorem monic_smith_paid_emitted_projection_divisible_at (p D S A n U H W t j l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (live : Γ ⊢[PRAAx] lt t n) (hj : Γ ⊢[PRAAx] lt j n) :
    let cap := succ H
    let q := pw p cap
    let F := prescribedMonicWord p cap D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let E := smithEmittedBasis P C p cap A n U
    let proj := residueMatrixProductRect P C E A n n
    let X := smithExponentWord P C p cap A n U
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] rem (entry (cell proj t j) l) (pw p (entry X t)) ≐ zero) := by
  intro cap q F C P Q d E proj X input paid hl
  let state := smithElimination P C p cap A n U t
  let M := smithStateField state 0
  let w₀ := smithStateField state 1
  let m := pred w₀
  let w := succ m
  let B := smithBasisPrefix P C p cap A n U t
  let cols := smithColumnPrefix P C p cap A n U t
  let orig := residueMatrixProductRect P C B A n n
  let a := quo (minimumValuationPosition p cap d (smithMatrixCells M w) (w*w)) d
  let r := quo a w
  let c := rem a w
  let L := smithRowMatrix P C M r c w
  let V := residueMatrixProductRect P C L B w n
  let next := residueMatrixProductRect P C V A n n
  let e := smithMatrixMinimum p cap d M w
  let s := activeColumnIndex cols w₀ j
  have hq : Γ ⊢[PRAAx] le two q := le_trans (prime_of_test hpc).andE₁ (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hd := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have expand := smith_elimination_width_succ P C p cap A n U t live
  have bound := le_congr ((smith_elimination_width P C p cap A n U t).eqSymm.eqTrans expand)
    (.eqRefl n) (monus_le n t)
  have hn : Γ ⊢[PRAAx] le one w := Order.succ_le_succ (zero_le m)
  have hr := (smith_matrix_minimum_position p cap d M w hd hn).andE₁
  have mine : Γ ⊢[PRAAx] smithEmittedExponent P C p cap A n U t ≐ e := by
    unfold smithEmittedExponent e
    ipra_congr (smithMatrixMinimum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl cap, .eqRefl d, .eqRefl M, expand]
  have exponent := (smith_exponent_word_at P C p cap A n U t live).eqTrans mine
  have projected := smith_emitted_projection_at P C p cap A n U t j l positive hd live hj hl
  refine (congrAp2 remF projected (congrAp2 powF exponent (.eqRefl p))).eqTrans ?_
  refine .orE (lt_or_le s w₀) ?_ ?_
  · let Δ := lt s w₀ :: Γ
    have foundCol : Δ ⊢[PRAAx] lt s w₀ := Prf.hyp0
    have foundOrig := active_column_found cols w₀ j foundCol
    have original := lt_congr foundOrig.eqSymm (.eqRefl n) hj.wk
    have old := monic_smith_paid_source_alignment p D S A n U H W t hpc hD found (le_of_lt live) input paid
    have aligned : Γ ⊢[PRAAx] activeColumnsAgree Q d M orig cols w := by
      have bit := (active_columns_agree_reflect Q d M orig cols w₀).iffMpr old
      have eq : Γ ⊢[PRAAx] activeColumnsAgreeBit Q d M orig cols w ≐ activeColumnsAgreeBit Q d M orig cols w₀ := by
        ipra_congr (activeColumnsAgreeBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
          with [.eqRefl Q, .eqRefl d, .eqRefl M, .eqRefl orig, .eqRefl cols, expand.eqSymm]
      exact (active_columns_agree_reflect Q d M orig cols w).iffMp (eq.eqTrans bit)
    have colLive := lt_congr (.eqRefl s) expand.wk foundCol
    have guards := monic_smith_paid_stage_guards p D S A n U H W t hpc hD found live input paid
    have pass := monic_smith_projected_pivot_divides_at p D S M B A cols w n H s l hpc.wk hD.wk hn.wk bound.wk colLive
      guards.wk.andE₁ original (active_columns_agree_at Q d M orig cols w s aligned.wk colLive) hl.wk
    have digit := entry_congr (entry_congr (.eqRefl (entry next r)) foundOrig.eqSymm) (.eqRefl l)
    exact (congrAp2 remF digit (.eqRefl (pw p e))).eqTrans pass
  · let Δ := le w₀ s :: Γ
    have gone : Δ ⊢[PRAAx] neg (smithColumnLive P C p cap A n U t j) :=
      .impI (le_lt_absurd Fm.bot (Prf.hyp0.wk : (lt s w₀ :: Δ) ⊢[PRAAx] le w₀ s) Prf.hyp0)
    have old := monic_smith_paid_killed_column p D S A n U H W t j hpc.wk hD.wk found.wk
      (le_of_lt live).wk hj.wk input.wk paid.wk gone
    have zeros := smith_zero_column_bit_at_width d orig w₀ w j expand.wk
      ((smith_zero_column_reflect d orig w₀ j).iffMpr old)
    have assoc := monic_residue_matrix_product_two_width_assoc_at (Γ := Δ) q D F S L B A w n n r j l
      hq.wk hD.wk fit.wk hr.wk bound.wk hj.wk hl.wk
    have val := assoc.eqTrans (smith_left_product_zero_column_at P C L orig w n r j l hr.wk hj.wk hl.wk zeros)
    exact (congrAp2 remF val (.eqRefl (pw p e))).eqTrans (rem_zero (pw p e))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEmittedDivisibility
