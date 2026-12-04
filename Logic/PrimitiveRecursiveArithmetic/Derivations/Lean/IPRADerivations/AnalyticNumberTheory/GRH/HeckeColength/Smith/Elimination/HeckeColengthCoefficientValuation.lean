import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitDigits
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthSelectedCoefficientCertificate

/-! Strict precision gives the exact valuation of the computed coefficient determinant. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientValuation

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp val_pw)
open HeckeColengthCoefficientPrefix (carryCoefficientPrefix)
open HeckeColengthColumnPrefixDeterminant (columnExponentSum determinantDigit)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitDigits (monic_raw_unit_digit_at)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedCoefficientCertificate (monic_coefficient_prefix_det_at)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- With a strict bound on the total exponent, each live determinant
digit is its actual natural-number coefficient without modular wrap. -/
theorem monic_coefficient_prefix_det_digits_below_precision (p D S A E m H N l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hN : Γ ⊢[PRAAx] le N m) (strict : Γ ⊢[PRAAx] lt (columnExponentSum E N) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let K := carryCoefficientPrefix P C A p E m N
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C K m l ≐ pw p (columnExponentSum E N) * eqb l zero) := by
  intro q C P K reduced hl
  let F := prescribedMonicWord p (succ H) D
  let x := pw p (columnExponentSum E N)
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have unit := monic_raw_unit_digit_at q D F S l hq hD fit hl
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have small : Γ ⊢[PRAAx] lt x (modulus P) :=
    lt_congr (.eqRefl x) fields.andE₁.eqSymm (pw_lt_exp hp strict)
  have positive := Common.pos_of_two_le (le_congr (.eqRefl two) fields.andE₁.eqSymm hq)
  have exactDigit : Γ ⊢[PRAAx] rem (x * eqb l zero) (modulus P) ≐ x * eqb l zero := by
    refine .orE (eq_or_ne l zero) ?_ ?_
    · have scalar : ((l ≐ zero) :: Γ) ⊢[PRAAx] x * eqb l zero ≐ x :=
        (congrMul (.eqRefl x) (eqb_of_eq Prf.hyp0)).eqTrans (Common.mul_one_right x)
      exact (Division.div_mod_of_lt positive.wk
        (lt_congr scalar.eqSymm (.eqRefl (modulus P)) small.wk)).andE₂
    · have scalar : (neg (l ≐ zero) :: Γ) ⊢[PRAAx] x * eqb l zero ≐ zero :=
        (congrMul (.eqRefl x) (eqb_of_ne Prf.hyp0)).eqTrans (mul_zero x)
      exact (congrAp2 remF scalar (.eqRefl (modulus P))).eqTrans ((rem_zero (modulus P)).eqTrans scalar.eqSymm)
  exact (monic_coefficient_prefix_det_at p D S A E m H N l hpc hD found hN reduced hl).eqTrans
    ((congrAp2 remF (congrMul (.eqRefl x) unit) (.eqRefl (modulus P))).eqTrans exactDigit)

/-- The first determinant digit represents the entire scalar determinant and has the prescribed valuation. -/
theorem monic_coefficient_prefix_det_valuation (p D S A E m H N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hN : Γ ⊢[PRAAx] le N m) (strict : Γ ⊢[PRAAx] lt (columnExponentSum E N) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let K := carryCoefficientPrefix P C A p E m N
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] val p (determinantDigit P C K m zero) ≐ columnExponentSum E N) := by
  intro q C P K reduced
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hl : Γ ⊢[PRAAx] lt zero (width P) :=
    lt_congr (.eqRefl zero) fields.andE₂.andE₁.eqSymm hD
  have digit := monic_coefficient_prefix_det_digits_below_precision p D S A E m H N zero
    hpc hD found hN strict reduced hl
  let e := columnExponentSum E N
  have value := digit.eqTrans ((congrMul (.eqRefl (pw p e)) (eqb_of_eq (.eqRefl zero))).eqTrans (Common.mul_one_right _))
  exact (congrVal (.eqRefl p) value).eqTrans (val_pw e (prime_of_test hpc).andE₁)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientValuation
