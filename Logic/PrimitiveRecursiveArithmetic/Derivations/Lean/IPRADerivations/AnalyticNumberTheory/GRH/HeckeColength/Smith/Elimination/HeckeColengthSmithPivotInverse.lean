import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithMatrixMinimum
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPrescribedPivot

/-! Normalize and invert the actual global Smith pivot in the original residue algebra. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPivotInverse

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_spec)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord first_monic_irreducible_word_passes)
open HeckeColengthMonicResidueRepack (packResidueVector pack_residue_vector_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (normalizedResidueRow normalizedSourceColumn normalized_source_column_row)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthPrimeActionField (prime_action_injective_of_irreducible)
open HeckeColengthPrimeInverse (primeInverseWord prime_inverse_word_agreement)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResiduePrimeDefect (primeDefectQuotient monic_residue_unit_lift_of_prime_congruence)
open HeckeColengthResidueSums (scalarVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitLift (correctedInverse)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum smith_matrix_cells_at smith_matrix_minimum_position)
open HeckeColengthSourceMinimum
  (minimumValuationPosition minimum_valuation_position_live minimum_normalized_coordinate_nonzero_below_cap)

set_option autoImplicit false
set_option maxHeartbeats 680000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The original computed minimum cell becomes nonzero at the
prime after removing its exact common power. -/
theorem smith_matrix_normalized_pivot_nonzero (p H D A n : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hD : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] le one n)
    (strict : Γ ⊢[PRAAx] lt (smithMatrixMinimum p H D A n) H) :
    let t := minimumValuationPosition p H D (smithMatrixCells A n) (n*n)
    let a := quo t D
    let i := quo a n
    let j := rem a n
    let l := rem t D
    let b := pw p (smithMatrixMinimum p H D A n)
    Γ ⊢[PRAAx] neg (rem (entry (normalizedResidueRow b D (cell A i j)) l) p ≐ zero) := by
  intro t a i j l b
  let Z := smithMatrixCells A n
  let V := normalizedSourceColumn b D Z (n*n)
  have nonempty : Γ ⊢[PRAAx] le one (n*n) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hn hn)
  have loc := smith_matrix_minimum_position p H D A n hD hn
  have live := (minimum_valuation_position_live p H D Z (n*n) hD nonempty).andE₁
  have addr : Γ ⊢[PRAAx] a ≐ n*i+j := (divide_spec n a hn).andE₁
  have selected : Γ ⊢[PRAAx] entry Z a ≐ cell A i j :=
    (entry_congr (.eqRefl Z) addr).eqTrans (smith_matrix_cells_at A n i j hn loc.andE₁ loc.andE₂.andE₁)
  have exactNorm : Γ ⊢[PRAAx] normalizedResidueRow b D (entry Z a) ≐
      normalizedResidueRow b D (cell A i j) := by
    ipra_congr (normalizedResidueRow (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl b, .eqRefl D, selected]
  have read := entry_congr ((normalized_source_column_row b D Z (n*n) a live).eqTrans exactNorm) (.eqRefl l)
  have nz : Γ ⊢[PRAAx] neg (rem (entry (entry V a) l) p ≐ zero) :=
    minimum_normalized_coordinate_nonzero_below_cap p H D Z (n*n) hp hD nonempty strict
  exact .impI (nz.wk.impE (((congrAp2 remF read (.eqRefl p)).wk).eqTrans Prf.hyp0))

/-- The computed prime inverse of the normalized global pivot lifts
to an inverse at the literal packet precision. -/
theorem monic_smith_normalized_pivot_inverse (p D S A n H : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] le one n) (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let d := width P
    let t := minimumValuationPosition p (succ H) d (smithMatrixCells A n) (n*n)
    let a := quo t d
    let b := pw p (smithMatrixMinimum p (succ H) d A n)
    let X := normalizedResidueRow b d (cell A (quo a n) (rem a n))
    let Y := residueWordVector p d (primeInverseWord P C p X)
    let Q := modulus P
    let T := productTable P C
    let U := unitVector P
    let M := productVector Q T d X Y
    let V := correctedInverse Q T d Y (scalarVector Q d p (primeDefectQuotient Q p d U M)) H
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] productVector Q T d X V ≐ U) := by
  intro q C P d t a b X Y Q T U M V strict
  let l := rem t d
  have hp := (prime_of_test hpc).andE₁
  have pPos := le_trans le_one_two hp
  have pLeq : Γ ⊢[PRAAx] le p q := le_base_pw (Order.lt_succ_of_le (zero_le H))
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp pLeq
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have live := (smith_matrix_minimum_position p (succ H) d A n dPos hn).andE₂.andE₂.andE₁
  have nz := smith_matrix_normalized_pivot_nonzero p (succ H) d A n pPos dPos hn strict
  have nonzero : Γ ⊢[PRAAx] neg (packResidueVector p D X ≐ zero) := by
    refine .impI ?_
    let Δ := (packResidueVector p D X ≐ zero) :: Γ
    have digitEq := digit_congr (.eqRefl p) (Prf.hyp0 : Δ ⊢[PRAAx] packResidueVector p D X ≐ zero) (.eqRefl l)
    have atDigit := pack_residue_vector_at p D X l pPos (lt_congr (.eqRefl l) fields.andE₂.andE₁ live)
    exact nz.wk.impE (atDigit.wk.eqSymm.eqTrans (digitEq.eqTrans (coef_zero_word pPos.wk l)))
  have multiple : Γ ⊢[PRAAx] q ≐ p*pw p H := (pw_succ p H).eqTrans (mul_comm _ _)
  have injective := prime_action_injective_of_irreducible q p (pw p H) D (firstMonicIrreducibleWord p D) S X hq hp pLeq
    multiple hpc hD found (first_monic_irreducible_word_passes p D found) nonzero
  have agreement := prime_inverse_word_agreement P C p X pPos injective
  exact monic_residue_unit_lift_of_prime_congruence q D (prescribedMonicWord p (succ H) D) S p X Y H
    hq hD fit pPos fields.andE₁.eqSymm agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPivotInverse
