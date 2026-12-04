import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithColumnPermutation

/-! Form the actual triangular matrix by putting projected original
columns in pivot order and dividing each row by its emitted prime power. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedProjection

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_spec)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (normalizedResidueRow subst_normalizedResidueRow normalized_residue_row_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (smithEmittedBasis subst_smithEmittedBasis)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithColumnPermutation
  (smithEmittedColumnWord subst_smithEmittedColumnWord smith_emitted_column_word_at)
open HeckeColengthSmithElimination (smithState)
open HeckeColengthSmithEliminationDeterminant (smithStateDeterminant smithDeterminantPaid)
open HeckeColengthSmithEmittedDivisibility (monic_smith_paid_emitted_projection_divisible_at)
open HeckeColengthSmithExponentWord (smithExponentWord subst_smithExponentWord)
open HeckeColengthSmithSourceColumns (smithEmittedColumn)
open HeckeColengthSmithTriangularProjection (smith_emitted_column_original_bound monic_smith_paid_subdiagonal_zero_at)

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def normalizedCell (P C p H A n U i j : PTm k) : PTm k :=
  let E := smithEmittedBasis P C p H A n U
  let X := residueMatrixProductRect P C E A n n
  let factors := smithExponentWord P C p H A n U
  let columns := smithEmittedColumnWord P C p H A n U
  normalizedResidueRow (pw p (entry factors i)) (width P) (cell X i (entry columns j))

ipra_subst normalizedCell [subst_smithEmittedBasis, subst_residueMatrixProductRect, subst_smithExponentWord,
  subst_smithEmittedColumnWord, subst_normalizedResidueRow, subst_cell, subst_entry, width, subst_fstT, subst_sndT,
  pw, subst_ap2]

private def data (P C p H A n U : PTm k) : PTm k := pairVector 6 ![P,C,p,H,A,n,U]
ipra_subst data [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 7) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 6 x i

private theorem field_at (P C p H A n U : PTm k) (i : Fin 7) :
    Γ ⊢[PRAAx] field (data P C p H A n U) i ≐ ![P,C,p,H,A,n,U] i :=
  pairVectorField_eq 6 ![P,C,p,H,A,n,U] (.eqRefl _) i

private def cellBody : PTm 3 :=
  let x := var 2
  normalizedCell (field x 0) (field x 1) (field x 2) (field x 3) (field x 4) (field x 5) (field x 6)
    (var 0) (var 1)

/-- The exact normalized original projection in computed column order. -/
def smithNormalizedProjection (P C p H A n U : PTm k) : PTm k :=
  table cellBody n n (data P C p H A n U)
ipra_subst smithNormalizedProjection [subst_table, subst_data]

/-- Read an actual normalized cell at its literal emitted column and row power. -/
theorem smith_normalized_projection_cell_at (P C p H A n U i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let E := smithEmittedBasis P C p H A n U
    let X := residueMatrixProductRect P C E A n n
    let factors := smithExponentWord P C p H A n U
    Γ ⊢[PRAAx] cell (smithNormalizedProjection P C p H A n U) i j ≐
      normalizedResidueRow (pw p (entry factors i)) (width P)
        (cell X i (smithEmittedColumn P C p H A n U j)) := by
  intro E X factors
  have cellEq : Γ ⊢[PRAAx] cell (smithNormalizedProjection P C p H A n U) i j ≐
      normalizedCell P C p H A n U i j := by
    refine (table_lookup cellBody n n (data P C p H A n U) i j hi hj).eqTrans ?_
    simp only [cellBody, subst_normalizedCell, subst_field, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ipra_congr (normalizedCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [field_at P C p H A n U 0, field_at P C p H A n U 1, field_at P C p H A n U 2,
        field_at P C p H A n U 3, field_at P C p H A n U 4, field_at P C p H A n U 5,
        field_at P C p H A n U 6, .eqRefl i, .eqRefl j]
  refine cellEq.eqTrans ?_
  unfold normalizedCell
  ipra_congr (normalizedResidueRow (var 0) (var 1) (cell (var 2) (var 3) (var 4)) : PTm 5)
    with [.eqRefl (pw p (entry factors i)), .eqRefl (width P), .eqRefl X, .eqRefl i,
      smith_emitted_column_word_at P C p H A n U j hj]

/-- Multiplying the computed normalized coefficient by its emitted
prime power recovers the exact original projected coefficient. -/
theorem monic_smith_paid_normalized_projection_factor_at (p D S A n U H W i j l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let E := smithEmittedBasis P C p cap A n U
    let factors := smithExponentWord P C p cap A n U
    let b := pw p (entry factors i)
    let proj := residueMatrixProductRect P C E A n n
    let J := smithEmittedColumn P C p cap A n U j
    let N := smithNormalizedProjection P C p cap A n U
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (cell proj i J) l ≐ b * entry (cell N i j) l) := by
  intro cap q C P Q d E factors b proj J N input paid hl
  let x := entry (cell proj i J) l
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hd := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have bound := smith_emitted_column_original_bound P C p cap A n U j hd hj
  have base : Γ ⊢[PRAAx] le one b := pw_one_le (le_trans le_one_two (prime_of_test hpc).andE₁) (entry factors i)
  have divisible := monic_smith_paid_emitted_projection_divisible_at p D S A n U H W i J l hpc hD found
    hi bound input paid hl
  have y := (entry_congr (smith_normalized_projection_cell_at P C p cap A n U i j hi hj) (.eqRefl l)).eqTrans
    (normalized_residue_row_at b d (cell proj i J) l hl)
  exact (divide_spec b x base).andE₁.eqTrans
    ((congrAdd (congrMul (.eqRefl b) y.eqSymm) divisible).eqTrans (add_zero _))

/-- Normalization preserves the exact zero below the literal pivot diagonal. -/
theorem monic_smith_paid_normalized_subdiagonal_zero_at (p D S A n U H W i j l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (earlier : Γ ⊢[PRAAx] lt j i) (hi : Γ ⊢[PRAAx] lt i n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (smithNormalizedProjection P C p cap A n U) i j) l ≐ zero) := by
  intro cap q C P input paid hl
  let b := pw p (entry (smithExponentWord P C p cap A n U) i)
  let E := smithEmittedBasis P C p cap A n U
  let proj := residueMatrixProductRect P C E A n n
  let J := smithEmittedColumn P C p cap A n U j
  have hj := lt_of_lt_of_le earlier (le_of_lt hi)
  have x := monic_smith_paid_subdiagonal_zero_at p D S A n U H W j i l hpc hD found earlier hi input paid hl
  have y := (entry_congr (smith_normalized_projection_cell_at P C p cap A n U i j hi hj) (.eqRefl l)).eqTrans
    (normalized_residue_row_at b (width P) (cell proj i J) l hl)
  exact y.eqTrans ((congrAp2 quoF x (.eqRefl b)).eqTrans (quo_zero b))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedProjection
