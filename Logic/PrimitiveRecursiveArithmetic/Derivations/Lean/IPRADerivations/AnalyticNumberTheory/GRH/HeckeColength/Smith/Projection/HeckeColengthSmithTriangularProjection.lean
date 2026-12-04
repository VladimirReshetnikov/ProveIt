import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithEmittedDivisibility

/-! In the actual emitted column order, the projected original matrix
is triangular. Its diagonal is the literal minimum-valuation pivot. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithTriangularProjection

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (remainder_small)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisible_residue_row_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_modulus_positive)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_two_width_assoc_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithActiveColumnSearch (active_column_of_address)
open HeckeColengthSmithBasisAction (monic_smith_basis_rect_action_at)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix smithBasisPivotColumn smithEmittedBasis)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithColumnAction (smith_column_action_at)
open HeckeColengthSmithColumnHistory (smithColumnLive smith_column_live_in_original smith_column_miss_persistent)
open HeckeColengthSmithColumnTrace (smith_pivot_column_live smith_emitted_column_deleted)
open HeckeColengthSmithElimination (smithElimination smithState smithStateField)
open HeckeColengthSmithEliminationDeterminant (smithStateDeterminant smithDeterminantPaid)
open HeckeColengthSmithEliminationWidth (smith_elimination_width smith_elimination_width_positive smith_elimination_width_succ)
open HeckeColengthSmithEmittedProjection (smith_emitted_projection_at)
open HeckeColengthSmithKilledColumns (smith_left_product_zero_column_at)
open HeckeColengthSmithKilledColumnTest (smith_zero_column_reflect smith_zero_column_bit_at_width)
open HeckeColengthSmithKilledColumnThrough (monic_smith_paid_killed_column)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smith_matrix_minimum_position)
open HeckeColengthSmithNextMinimum (reduced_matrix_cell)
open HeckeColengthSmithNextSourceReadback (smith_pivot_ordinals_at_width)
open HeckeColengthSmithPaidStage (monic_smith_paid_stage_guards)
open HeckeColengthSmithRowMatrix (smithRowMatrix)
open HeckeColengthSmithSourceAlignment
  (activeColumnsAgree activeColumnsAgreeBit active_columns_agree_reflect active_columns_agree_at)
open HeckeColengthSmithSourceAlignmentThrough (monic_smith_paid_source_alignment)
open HeckeColengthSmithSourceColumns (smithColumnPrefix smithEmittedColumn)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The actual emitted pivot address is an ambient original column. -/
theorem smith_emitted_column_original_bound (P C p H A n U t : PTm k)
    (hD : Γ ⊢[PRAAx] le one (width P)) (live : Γ ⊢[PRAAx] lt t n) :
    Γ ⊢[PRAAx] lt (smithEmittedColumn P C p H A n U t) n := by
  let state := smithElimination P C p H A n U t
  let cols := smithColumnPrefix P C p H A n U t
  let w := smithStateField state 1
  let c := smithBasisPivotColumn P p H state
  let j := smithEmittedColumn P C p H A n U t
  have pos := smith_elimination_width_positive P C p H A n U t live
  have location := smith_pivot_column_live P p H state hD pos
  have active : Γ ⊢[PRAAx] smithColumnLive P C p H A n U t j :=
    active_column_of_address cols w j c location (.eqRefl _)
  exact smith_column_live_in_original P C p H A n U t j hD (le_of_lt live) active

/-- A missing original column is exactly zero on the corresponding
emitted projection row, in the full computed emitted basis product. -/
theorem monic_smith_paid_emitted_zero_at_absent (p D S A n U H W t j l : PTm k)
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
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] neg (smithColumnLive P C p cap A n U t j)) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (cell proj t j) l ≐ zero) := by
  intro cap q F C P Q d E proj input paid gone hl
  let state := smithElimination P C p cap A n U t
  let M := smithStateField state 0
  let w₀ := smithStateField state 1
  let m := pred w₀
  let w := succ m
  let B := smithBasisPrefix P C p cap A n U t
  let orig := residueMatrixProductRect P C B A n n
  let a := quo (minimumValuationPosition p cap d (smithMatrixCells M w) (w*w)) d
  let r := quo a w
  let c := rem a w
  let L := smithRowMatrix P C M r c w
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
  have projected := smith_emitted_projection_at P C p cap A n U t j l positive hd live hj hl
  have old := monic_smith_paid_killed_column p D S A n U H W t j hpc hD found
    (le_of_lt live) hj input paid gone
  have zeros := smith_zero_column_bit_at_width d orig w₀ w j expand
    ((smith_zero_column_reflect d orig w₀ j).iffMpr old)
  have assoc := monic_residue_matrix_product_two_width_assoc_at q D F S L B A w n n r j l
    hq hD fit hr bound hj hl
  exact projected.eqTrans (assoc.eqTrans (smith_left_product_zero_column_at P C L orig w n r j l hr hj hl zeros))

/-- The exact entries below the diagonal vanish when the original
columns are addressed in the actual computed pivot order. -/
theorem monic_smith_paid_subdiagonal_zero_at (p D S A n U H W i t l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (earlier : Γ ⊢[PRAAx] lt i t) (live : Γ ⊢[PRAAx] lt t n) :
    let cap := succ H
    let q := pw p cap
    let F := prescribedMonicWord p cap D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let E := smithEmittedBasis P C p cap A n U
    let proj := residueMatrixProductRect P C E A n n
    let j := smithEmittedColumn P C p cap A n U i
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (cell proj t j) l ≐ zero) := by
  intro cap q F C P Q d E proj j input paid hl
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hd := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have hi := lt_of_lt_of_le earlier (le_of_lt live)
  have hj := smith_emitted_column_original_bound P C p cap A n U i hd hi
  have gone := smith_emitted_column_deleted P C p cap A n U i hd hi
  have remains := smith_column_miss_persistent P C p cap A n U (succ i) t j hd (le_of_lt live) earlier gone
  exact monic_smith_paid_emitted_zero_at_absent p D S A n U H W t j l hpc hD found live hj input paid remains hl

/-- At the emitted diagonal address the original projected coefficient
is the literal pivot of the actual active packed matrix. -/
theorem monic_smith_paid_emitted_diagonal_at (p D S A n U H W t l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (live : Γ ⊢[PRAAx] lt t n) :
    let cap := succ H
    let q := pw p cap
    let F := prescribedMonicWord p cap D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let E := smithEmittedBasis P C p cap A n U
    let proj := residueMatrixProductRect P C E A n n
    let j := smithEmittedColumn P C p cap A n U t
    let state := smithElimination P C p cap A n U t
    let M := smithStateField state 0
    let w := succ (pred (smithStateField state 1))
    let a := quo (minimumValuationPosition p cap d (smithMatrixCells M w) (w*w)) d
    let r := quo a w
    let c := rem a w
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (cell proj t j) l ≐ entry (cell M r c) l) := by
  intro cap q F C P Q d E proj j state M w a r c input paid hl
  let w₀ := smithStateField state 1
  let m := pred w₀
  let B := smithBasisPrefix P C p cap A n U t
  let cols := smithColumnPrefix P C p cap A n U t
  let orig := residueMatrixProductRect P C B A n n
  let L := smithRowMatrix P C M r c w
  let V := residueMatrixProductRect P C L B w n
  let Y := residueMatrixProductRect P C L orig w n
  have hq : Γ ⊢[PRAAx] le two q := le_trans (prime_of_test hpc).andE₁ (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hd := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have expand := smith_elimination_width_succ P C p cap A n U t live
  have bound := le_congr ((smith_elimination_width P C p cap A n U t).eqSymm.eqTrans expand)
    (.eqRefl n) (monus_le n t)
  have hn : Γ ⊢[PRAAx] le one w := Order.succ_le_succ (zero_le m)
  have loc := smith_matrix_minimum_position p cap d M w hd hn
  have hr := loc.andE₁
  have hc := loc.andE₂.andE₁
  have hj := smith_emitted_column_original_bound P C p cap A n U t hd live
  have address : Γ ⊢[PRAAx] j ≐ entry cols c :=
    entry_congr (.eqRefl cols) (smith_pivot_ordinals_at_width P p cap state w expand).andE₂
  have origLive := lt_congr address (.eqRefl n) hj
  have old := monic_smith_paid_source_alignment p D S A n U H W t hpc hD found (le_of_lt live) input paid
  have aligned : Γ ⊢[PRAAx] activeColumnsAgree Q d M orig cols w := by
    have bit := (active_columns_agree_reflect Q d M orig cols w₀).iffMpr old
    have eq : Γ ⊢[PRAAx] activeColumnsAgreeBit Q d M orig cols w ≐ activeColumnsAgreeBit Q d M orig cols w₀ := by
      ipra_congr (activeColumnsAgreeBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
        with [.eqRefl Q, .eqRefl d, .eqRefl M, .eqRefl orig, .eqRefl cols, expand.eqSymm]
    exact (active_columns_agree_reflect Q d M orig cols w).iffMp (eq.eqTrans bit)
  have cmp := smith_column_action_at P C L M orig w w n r c (entry cols c) l positive hr hc origLive hl
    (active_columns_agree_at Q d M orig cols w c aligned hc)
  have sheared := monic_smith_basis_rect_action_at q D F S M M r c w w r c l hq hD fit hr hr hc hl
  have guards := monic_smith_paid_stage_guards p D S A n U H W t hpc hD found live input paid
  have canonical := divisible_residue_row_at Q d one (cell M r c) l
    (reduced_matrix_cell Q d M w r c hn hr hc guards.andE₁) hl
  have assoc := monic_residue_matrix_product_two_width_assoc_at q D F S L B A w n n r j l hq hD fit hr bound hj hl
  have moved := entry_congr (entry_congr (.eqRefl (entry Y r)) address) (.eqRefl l)
  have atEnd := (sheared.andE₁.impE (.eqRefl r)).eqTrans (remainder_small Q (entry (cell M r c) l) positive canonical.andE₁)
  exact (smith_emitted_projection_at P C p cap A n U t j l positive hd live hj hl).eqTrans
    (assoc.eqTrans (moved.eqTrans (cmp.eqSymm.eqTrans atEnd)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithTriangularProjection
