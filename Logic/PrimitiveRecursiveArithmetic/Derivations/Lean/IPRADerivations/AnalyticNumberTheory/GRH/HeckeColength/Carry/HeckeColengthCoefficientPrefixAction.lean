import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCoefficientPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnPrefixLive
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixAssociative
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixRelation

/-! Read the next cumulative coefficient action on the exact original source rows. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefixAction

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCoefficientPrefix (coefficientCarryStep carryCoefficientPrefix carry_coefficient_prefix_zero carry_coefficient_prefix_succ)
open HeckeColengthColumnPrefix (carryColumnPrefix carry_column_prefix_zero carry_column_prefix_succ)
open HeckeColengthColumnPrefixLive (monic_prescribed_column_prefix_live)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn)
open HeckeColengthPivotSelection (carryColumn)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_assoc_at)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices residue_matrix_product_congr_at)
open HeckeColengthResidueMatrixIdentity (residueIdentity monic_residue_identity_left_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct subst_residueMatrixProduct monic_scaled_carry_product_readback)
open HeckeColengthResidueMatrixRelation (equal_residue_matrices_refl)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 580000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem matrix_product_first_congr (P C A m : PTm k) {K L : PTm k}
    (h : Γ ⊢[PRAAx] K ≐ L) :
    Γ ⊢[PRAAx] residueMatrixProduct P C K A m ≐ residueMatrixProduct P C L A m := by
  ipra_congr (residueMatrixProduct (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl P, .eqRefl C, h, .eqRefl A, .eqRefl m]

private theorem matrix_entry_congr (i j l : PTm k) {A B : PTm k} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] entry (cell A i j) l ≐ entry (cell B i j) l :=
  entry_congr (entry_congr (entry_congr h (.eqRefl i)) (.eqRefl j)) (.eqRefl l)

/-- The empty coefficient prefix acts as the identity on the original
source, reduced in the packet's own residue basis. -/
theorem monic_coefficient_prefix_zero_action_at (q D F S A p E m i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let K := carryCoefficientPrefix P C A p E m zero
    let X := carryColumnPrefix P C A p E m zero
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C K A m) i j) l ≐
      rem (entry (cell X i j) l) (modulus P)) := by
  intro C P K X hl
  have kin := matrix_product_first_congr P C A m (carry_coefficient_prefix_zero (Γ := Γ) P C A p E m)
  have xin := matrix_entry_congr i j l (carry_column_prefix_zero (Γ := Γ) P C A p E m)
  exact (matrix_entry_congr i j l kin).eqTrans
    ((monic_residue_identity_left_at q D F S A m i j l hq hD hF hi hj hl).eqTrans
      (congrAp2 remF xin.eqSymm (.eqRefl (modulus P))))

/-- If the accumulated coefficients act as the current source stage,
then the next multiplied coefficients act as the next original carry. -/
theorem monic_coefficient_prefix_successor_action_at (p D S A E m H N i j l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hN : Γ ⊢[PRAAx] lt N m) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let K := carryCoefficientPrefix P C A p E m N
    let X := carryColumnPrefix P C A p E m N
    let K' := carryCoefficientPrefix P C A p E m (succ N)
    let X' := carryColumnPrefix P C A p E m (succ N)
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) m (residueMatrixProduct P C K A m) X) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C K' A m) i j) l ≐ entry (cell X' i j) l) := by
  intro q F C P K X K' X' first previous hl
  let a := pw p (entry E N)
  let M := carryColumn P C X a m N
  let mul := residueMatrixProduct P C
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have live := monic_prescribed_column_prefix_live p D S A E m H N hpc hD found hN first
  have nextK : Γ ⊢[PRAAx] K' ≐ mul M K m := carry_coefficient_prefix_succ P C A p E m N
  have nextX := matrix_entry_congr i j l (carry_column_prefix_succ (Γ := Γ) P C A p E m N)
  have compose := matrix_entry_congr i j l (matrix_product_first_congr P C A m nextK)
  have assoc := monic_residue_matrix_product_assoc_at q D F S M K A m i j l hq hD fit hi hj hl
  have replace := residue_matrix_product_congr_at P C M (mul K A m) M X m i j l pos hi hj hl
    (equal_residue_matrices_refl (modulus P) (width P) m M) previous
  have action := monic_scaled_carry_product_readback q D F S X a m N i j l hq hD fit hi hj live hl
  exact compose.eqTrans (assoc.eqTrans (replace.eqTrans (action.eqTrans nextX.eqSymm)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefixAction
