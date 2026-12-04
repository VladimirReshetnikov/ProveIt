import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCoefficientPrefixDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthSelectedCoefficientAction
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueIdentityDeterminant

/-! The exact selected coefficient witness has its scalar determinant and all carried restrictions. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedCoefficientCertificate

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthCoefficientPrefix (carryCoefficientPrefix)
open HeckeColengthCoefficientPrefixDeterminant (monic_coefficient_prefix_det_scale_at)
open HeckeColengthColumnPrefixDeterminant (columnExponentSum determinantDigit)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width order selectedMinor)
open HeckeColengthPivotMatrix (sourceColumn unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueIdentityDeterminant (monic_residue_identity_det_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedCoefficientAction (monic_prescribed_selected_coefficient_action_divisible_at)
open HeckeColengthSelectedPivot (selected_minor_source_column_reduced)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The actual coefficient prefix has determinant given by the prime
power at the exact sum of its prescribed exponents. -/
theorem monic_coefficient_prefix_det_at (p D S A E m H N l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N m) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let K := carryCoefficientPrefix P C A p E m N
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C K m l ≐
      rem (pw p (columnExponentSum E N) * entry (unitVector P) l) (modulus P)) := by
  intro q C P K reduced hl
  let F := prescribedMonicWord p (succ H) D
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have base := monic_residue_identity_det_at q D F S m l hq hD fit hl
  exact (monic_coefficient_prefix_det_scale_at p D S A E m H N l hpc hD found hN reduced hl).eqTrans
    (congrAp2 remF (congrMul (.eqRefl (pw p (columnExponentSum E N))) base) (.eqRefl (modulus P)))

/-- The original selected input supplies one actual coefficient witness.
Its determinant is the prescribed scalar and its action meets the
prescribed restriction at every live coordinate of each selected column. -/
theorem monic_prescribed_selected_coefficient_certificate_at (p D S v W E H J i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (he : Γ ⊢[PRAAx] le (entry E J) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let A := selectedMinor P v W
    let m := order P
    let K := carryCoefficientPrefix P C A p E m m
    let Y := residueMatrixProduct P C K A m
    (Γ ⊢[PRAAx] lt J m) →
    (Γ ⊢[PRAAx] lt i m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C K m l ≐ rem (pw p (columnExponentSum E m) * entry (unitVector P) l) (modulus P) ⋏
      rem (entry (cell Y i J) l) (pw p (entry E J)) ≐ zero) := by
  intro q C P A m K Y hJ hi hl
  have hp : Γ ⊢[PRAAx] le one p := le_trans le_one_two (prime_of_test hpc).andE₁
  have pos := raw_packet_modulus_positive q D C S (pw_one_le hp (succ H))
  have init := selected_minor_source_column_reduced P v W zero pos (lt_of_le_of_lt (zero_le J) hJ)
  exact .andI (monic_coefficient_prefix_det_at p D S A E m H m l hpc hD found (le_refl m) init hl)
    (monic_prescribed_selected_coefficient_action_divisible_at p D S v W E H J m i l hpc hD found he hJ (le_refl m) hi hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedCoefficientCertificate
