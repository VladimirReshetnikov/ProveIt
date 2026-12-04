import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPivotInverse

/-! The global minimum pivot passes the bounded quotient search for every
reduced cell of the same residue matrix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPivotQuotient

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (power_positive)
open HeckeColengthFactoredPivot (quotient_of_factored_pair)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn
  (divisibleResidueRow normalizedResidueRow normalized_residue_row_factor)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotQuotient (findQuotient)
open HeckeColengthQuotientSearch (quotientBound)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum smith_matrix_minimum_position smith_matrix_cell_divisible_at_minimum)
open HeckeColengthSmithPivotInverse (monic_smith_normalized_pivot_inverse)
open HeckeColengthSourceMinimum (minimumValuationPosition)
open TerminalJetResidueProducts (scaledCoordinates)

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Every reduced live cell has the exact common factor selected on
the full matrix. The quotient code uses ordinary coordinate division. -/
theorem smith_matrix_normalized_cell_factor (p H q D A n i j : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] le one n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (reduced : Γ ⊢[PRAAx] divisibleResidueRow q D one (cell A i j)) :
    let b := pw p (smithMatrixMinimum p H D A n)
    Γ ⊢[PRAAx] scaledCoordinates q D b (normalizedResidueRow b D (cell A i j)) (cell A i j) := by
  intro b
  exact normalized_residue_row_factor q D b (cell A i j) hq (power_positive p _ hp)
    (smith_matrix_cell_divisible_at_minimum p H q D A n i j hD hn hi hj reduced)

/-- The literal global pivot divides an arbitrary reduced cell. This uses
the same bounded quotient search as the original marked carry. -/
theorem monic_smith_pivot_quotient_live (p D S A n H i j : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] le one n) (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let t := minimumValuationPosition p (succ H) d (smithMatrixCells A n) (n*n)
    let a := quo t d
    let X := cell A (quo a n) (rem a n)
    let Y := cell A i j
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d one X) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d one Y) →
    (Γ ⊢[PRAAx] lt (findQuotient P C X Y) (quotientBound P)) := by
  intro q C P Q d t a X Y strict reducedX reducedY
  let b := pw p (smithMatrixMinimum p (succ H) d A n)
  have hp := (prime_of_test hpc).andE₁
  have pPos := le_trans le_one_two hp
  have pLeq : Γ ⊢[PRAAx] le p q := le_base_pw (Order.lt_succ_of_le (zero_le H))
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp pLeq
  have qPos := le_trans le_one_two hq
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) qPos
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have positive : Γ ⊢[PRAAx] le one Q := le_congr (.eqRefl one) fields.andE₁.eqSymm qPos
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have loc := smith_matrix_minimum_position p (succ H) d A n dPos hn
  have scaleX := smith_matrix_normalized_cell_factor p (succ H) Q d A n (quo a n) (rem a n)
    pPos positive dPos hn loc.andE₁ loc.andE₂.andE₁ reducedX
  have scaleY := smith_matrix_normalized_cell_factor p (succ H) Q d A n i j pPos positive dPos hn hi hj reducedY
  have inverse := monic_smith_normalized_pivot_inverse p D S A n H hpc hD hn found strict
  exact quotient_of_factored_pair q D (prescribedMonicWord p (succ H) D) S b X Y
    (normalizedResidueRow b d X) (normalizedResidueRow b d Y) _ hq hD fit scaleX scaleY inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPivotQuotient
