import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthCoefficientValuation

/-! Precision can be set before evaluating the original raw packet using its fixed source dimensions. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedPrecision

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open HeckeColengthCoefficientPrefix (carryCoefficientPrefix)
open HeckeColengthCoefficientValuation
  (monic_coefficient_prefix_det_digits_below_precision monic_coefficient_prefix_det_valuation)
open HeckeColengthColumnPrefixDeterminant (columnExponentSum determinantDigit subst_columnExponentSum)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMixedRadixRawMatrix (rawMatrixOrder)
open HeckeColengthMixedRadixRawMinor (mixed_radix_raw_packet_fields)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width order residuePacket selectedMinor)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct)
open HeckeColengthResidueUnitDeterminant (residueDimensions rawPacketFromTensor)
open HeckeColengthResidueUnitSearch (residueUnitWord)
open HeckeColengthSelectedCoefficientAction (monic_prescribed_selected_coefficient_action_divisible_at)
open HeckeColengthSelectedPivot (selected_minor_source_column_reduced)

set_option autoImplicit false
set_option maxHeartbeats 640000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The source class, exponent and Weyl enumerations determine the raw
matrix order before the modulus and tensor are evaluated. -/
theorem raw_packet_tensor_order (q D C S : PTm k) :
    Γ ⊢[PRAAx] order (rawPacketFromTensor q D C S) ≐ rawMatrixOrder S :=
  (mixed_radix_raw_packet_fields
    (residuePacket q D zero zero (residueUnitWord (residueDimensions q D) C)) C S).andE₂.andE₂.andE₁

private theorem column_exponent_le_sum (E J m : PTm k) (hJ : Γ ⊢[PRAAx] lt J m) :
    Γ ⊢[PRAAx] le (entry E J) (columnExponentSum E m) := by
  change Γ ⊢[PRAAx] le (entry E J) (ap2 (sumF (entry (var 1) (var 0))) m E)
  have ht := LeanProofs.IPRA.term_le_sum (entry (var 1) (var 0) : PTm 2) (x := E) hJ
  simpa only [inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using ht

/-- A cap on the source restriction sum gives one extra digit of
precision for the actual coefficient determinant and suffices for
every prescribed restriction in its action on the selected input. -/
theorem monic_selected_coefficient_bounded_precision_at (p D S v W E H J i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (budget : Γ ⊢[PRAAx] le (columnExponentSum E (rawMatrixOrder S)) H) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let A := selectedMinor P v W
    let m := order P
    let K := carryCoefficientPrefix P C A p E m m
    let Y := residueMatrixProduct P C K A m
    (Γ ⊢[PRAAx] lt J m) → (Γ ⊢[PRAAx] lt i m) → (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C K m l ≐ pw p (columnExponentSum E (rawMatrixOrder S)) * eqb l zero ⋏
      val p (determinantDigit P C K m zero) ≐ columnExponentSum E (rawMatrixOrder S) ⋏
      rem (entry (cell Y i J) l) (pw p (entry E J)) ≐ zero) := by
  intro q C P A m K Y hJ hi hl
  have rank := raw_packet_tensor_order (Γ := Γ) q D C S
  have sameSum : Γ ⊢[PRAAx] columnExponentSum E m ≐ columnExponentSum E (rawMatrixOrder S) := by
    ipra_congr (columnExponentSum (var 0) (var 1) : PTm 2) with [.eqRefl E, rank]
  have bound := le_congr sameSum.eqSymm (.eqRefl H) budget
  have strict := Order.lt_succ_of_le bound
  have exponent := le_trans (column_exponent_le_sum E J m hJ) (le_of_lt strict)
  have hp : Γ ⊢[PRAAx] le one p := le_trans le_one_two (prime_of_test hpc).andE₁
  have pos := raw_packet_modulus_positive q D C S (pw_one_le hp (succ H))
  have init := selected_minor_source_column_reduced P v W zero pos (lt_of_le_of_lt (zero_le J) hJ)
  have digits := monic_coefficient_prefix_det_digits_below_precision p D S A E m H m l
    hpc hD found (le_refl m) strict init hl
  have valuation := monic_coefficient_prefix_det_valuation p D S A E m H m
    hpc hD found (le_refl m) strict init
  have carried := monic_prescribed_selected_coefficient_action_divisible_at p D S v W E H J m i l
    hpc hD found exponent hJ (le_refl m) hi hl
  exact .andI (digits.eqTrans (congrMul (congrAp2 powF sameSum (.eqRefl p)) (.eqRefl (eqb l zero))))
    (.andI (valuation.eqTrans sameSum) carried)

/-- The original packet can use exactly one more digit than the sum
of the supplied restriction exponents, even when that sum is zero. -/
theorem monic_selected_coefficient_source_precision_at (p D S v W E J i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let H := columnExponentSum E (rawMatrixOrder S)
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let A := selectedMinor P v W
    let m := order P
    let K := carryCoefficientPrefix P C A p E m m
    let Y := residueMatrixProduct P C K A m
    (Γ ⊢[PRAAx] lt J m) → (Γ ⊢[PRAAx] lt i m) → (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C K m l ≐ pw p H * eqb l zero ⋏
      val p (determinantDigit P C K m zero) ≐ H ⋏
      rem (entry (cell Y i J) l) (pw p (entry E J)) ≐ zero) :=
  monic_selected_coefficient_bounded_precision_at p D S v W E (columnExponentSum E (rawMatrixOrder S)) J i l
    hpc hD found (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedPrecision
