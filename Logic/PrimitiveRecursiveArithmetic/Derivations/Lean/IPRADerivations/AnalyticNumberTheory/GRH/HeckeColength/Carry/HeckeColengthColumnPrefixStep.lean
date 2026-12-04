import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnPrefixReduced
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnStep

/-!
# The current computed stage enforces its scheduled restriction
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixStep

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthColumnPrefix (carryColumnPrefix carry_column_prefix_succ)
open HeckeColengthColumnPrefixReduced (monic_prescribed_column_prefix_source_reduced)
open HeckeColengthColumnStep (monic_prescribed_column_step_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width order selectedMinor)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn unitVector)
open HeckeColengthPivotSelection (carryColumn)
open HeckeColengthQuotientWitness (scaledUnit)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedPivot (selected_minor_source_column_reduced)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The current literal carry has its prescribed coefficient determinant
and puts the computed successor column in the prescribed prime-power ideal. -/
theorem monic_prescribed_column_prefix_step_at (p D S A E m H N i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hN : Γ ⊢[PRAAx] lt N m) (hi : Γ ⊢[PRAAx] lt i m)
    (he : Γ ⊢[PRAAx] le (entry E N) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let e := pw p (entry E N)
    let B := carryColumnPrefix P C A p E m N
    let B' := carryColumnPrefix P C A p E m (succ N)
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx]
      entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
        (carryColumn P C B e m N) m) l ≐ entry (scaledUnit P e) l ⋏
      rem (entry (cell B' i N) l) e ≐ zero) := by
  intro q C P e B B' first hl
  have ready := monic_prescribed_column_prefix_source_reduced p D S A E m H N hpc hD found hN first
  have proof := monic_prescribed_column_step_at p D S B m N (entry E N) H i l hpc hD found hN hi he ready hl
  have eq := carry_column_prefix_succ (Γ := Γ) P C A p E m N
  have cellEq := entry_congr (entry_congr (entry_congr eq (.eqRefl i)) (.eqRefl N)) (.eqRefl l)
  exact .andI proof.andE₁ ((congrAp2 remF cellEq (.eqRefl e)).eqTrans proof.andE₂)

/-- The step certificate starts from the original packed selected minor. -/
theorem monic_prescribed_selected_column_prefix_step_at (p D S v W E H N i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (he : Γ ⊢[PRAAx] le (entry E N) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let A := selectedMinor P v W
    let m := order P
    let e := pw p (entry E N)
    let B := carryColumnPrefix P C A p E m N
    let B' := carryColumnPrefix P C A p E m (succ N)
    (Γ ⊢[PRAAx] lt N m) →
    (Γ ⊢[PRAAx] lt i m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx]
      entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
        (carryColumn P C B e m N) m) l ≐ entry (scaledUnit P e) l ⋏
      rem (entry (cell B' i N) l) e ≐ zero) := by
  intro q C P A m e B B' hN hi hl
  have qPos := raw_packet_modulus_positive q D C S (pw_one_le (le_trans le_one_two (prime_of_test hpc).andE₁) (succ H))
  have initial := selected_minor_source_column_reduced P v W zero qPos (lt_of_le_of_lt (zero_le N) hN)
  exact monic_prescribed_column_prefix_step_at p D S A E m H N i l hpc hD found hN hi he initial hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixStep
