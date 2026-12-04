import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithInitialPayment
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueInverseSearch
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPackedCanonical

/-! The initial Smith witness is searched at the original packet
precision. The word-compiled matrix automatically has the canonical
input guard. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaymentSearch

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueInverseSearch (residueQuotient subst_residueQuotient residue_quotient_of_product)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthPackedSmithInput (packedSmithInput)
open HeckeColengthSmithElimination (smithState subst_smithState)
open HeckeColengthSmithEliminationDeterminant (smithDeterminantPaid smithStateDeterminant subst_smithStateDeterminant)
open HeckeColengthSmithInitialPayment (monic_smith_initial_paid)
open HeckeColengthSmithPackedCanonical (packed_smith_input_canonical)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Search for the determinant payment of the exact initial Smith state. -/
def smithPayment (P C p H A n : PTm k) : PTm k :=
  let U := unitVector P
  let X := smithStateDeterminant P C U (smithState A n zero U)
  let Y := scalarVector (modulus P) (width P) (pw p H) U
  residueQuotient P C X Y

ipra_subst smithPayment [subst_residueQuotient, subst_scalarVector, subst_smithStateDeterminant, subst_smithState,
  unitVector, residueWordVector, subst_digitRows, modulus, width, unitWord, pw, subst_ap2,
  subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero]

/-- Any actual payment certificate at this precision proves the
computed multiplier itself pays the exact same initial state. -/
theorem smith_payment_of_certificate (P C p H A n W : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P)) :
    let U := unitVector P
    let X := smithStateDeterminant P C U (smithState A n zero U)
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H X W) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H X (smithPayment P C p H A n)) := by
  intro U X paid
  exact residue_quotient_of_product P C X (scalarVector (modulus P) (width P) (pw p H) U)
    W positive ⟨_, _, rfl⟩ paid

/-- For the actual row-major source word, an exact determinant
payment supplies both guards of the paid Smith calculation, with
the payment returned by the original bounded quotient program. -/
theorem monic_packed_source_initial_guards (p D S H A n W : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let U := unitVector P
    let B := packedSmithInput P A n n
    let X := smithStateDeterminant P C U (smithState B n zero U)
    (Γ ⊢[PRAAx] productVector Q T d (residueDeterminant Q T d U B n) W ≐ scalarVector Q d (pw p H) U) →
    (Γ ⊢[PRAAx] (smithCanonicalBit Q d B n ≐ one) ⋏
      smithDeterminantPaid P C p H X (smithPayment P C p H B n)) := by
  intro q C P Q d T U B X paid
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le one q := le_trans (le_trans le_one_two hp) (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have positive := raw_packet_modulus_positive q D C S hq
  exact .andI (packed_smith_input_canonical P A n positive)
    (smith_payment_of_certificate P C p H B n W positive (monic_smith_initial_paid p D S H B n W hpc hD paid))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaymentSearch
