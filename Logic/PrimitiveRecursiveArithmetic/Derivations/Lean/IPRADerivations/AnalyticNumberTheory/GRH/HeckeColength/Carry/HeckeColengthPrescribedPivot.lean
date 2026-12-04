import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthMinimumPivotSearch
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrimeActionField

/-!
# A live pivot in the original lifted prime-power packet

Below the precision cap the computed normalized row has a
nonzero coefficient. The actual accepted prime divisor supplies the
inverse in this case. The cap case uses the original zero quotient.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrescribedPivot

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open HeckeColengthIrreducibleSearch
  (monicIrreducibleBit firstMonicIrreducibleWord first_monic_irreducible_word_passes)
open HeckeColengthMinimumPivotSearch (monic_source_pivot_of_minimum_prime_action)
open HeckeColengthMonicResidueRepack (packResidueVector pack_residue_vector_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (liftMonicWord lift_monic_word_lt prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn normalizedSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn)
open HeckeColengthPivotSelection (choosePivot)
open HeckeColengthPrimeActionField (prime_action_injective_of_irreducible)
open HeckeColengthPrimeInverse (primeActionInjective)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSourceMinimum (minimumValuation minimumValuationPosition
  minimum_valuation_position_live minimum_normalized_coordinate_nonzero_below_cap)

set_option autoImplicit false
set_option maxHeartbeats 570000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem repacked_word_nonzero (p D A l : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hl : Γ ⊢[PRAAx] lt l D)
    (nz : Γ ⊢[PRAAx] neg (rem (entry A l) p ≐ zero)) :
    Γ ⊢[PRAAx] neg (packResidueVector p D A ≐ zero) := by
  refine .impI ?_
  let Δ := (packResidueVector p D A ≐ zero) :: Γ
  have eq : Δ ⊢[PRAAx] packResidueVector p D A ≐ zero := Prf.hyp0
  have digitEq := digit_congr (.eqRefl p) eq (.eqRefl l)
  have zeroDigit : Δ ⊢[PRAAx] digit p zero l ≐ zero := coef_zero_word hp.wk l
  exact nz.wk.impE ((pack_residue_vector_at p D A l hp hl).wk.eqSymm.eqTrans (digitEq.eqTrans zeroDigit))

/-- The actual source pivot search is live for an accepted
prime monic word and a reduced nonempty source column. -/
theorem monic_lifted_source_pivot_live (p D F S A c n H : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw p D)) (accepted : Γ ⊢[PRAAx] monicIrreducibleBit p D F ≐ one)
    (hn : Γ ⊢[PRAAx] le one n) :
    let q := pw p (succ H)
    let C := monicProductWord q D (liftMonicWord p q D F)
    let P := rawPacketFromTensor q D C S
    let Z := sourceColumn A n c
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one Z n) →
    (Γ ⊢[PRAAx] lt (choosePivot P C Z n) n) := by
  intro q C P Z reduced
  let d := width P
  let prec := succ H
  let e := minimumValuation p prec d Z n
  let r := minimumValuationPosition p prec d Z n
  let V := normalizedSourceColumn (pw p e) d Z n
  let X := entry V (quo r d)
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have pos : Γ ⊢[PRAAx] le one p := le_trans le_one_two hp
  have pLeq : Γ ⊢[PRAAx] le p q := le_base_pw (Order.lt_succ_of_le (zero_le H))
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp pLeq
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have dEq : Γ ⊢[PRAAx] d ≐ D := fields.andE₂.andE₁
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) dEq.eqSymm hD
  have multiple : Γ ⊢[PRAAx] q ≐ p*pw p H := (pw_succ p H).eqTrans (mul_comm _ _)
  refine monic_source_pivot_of_minimum_prime_action q D (liftMonicWord p q D F) S p A c n H hq hD
    (lift_monic_word_lt p q D F (le_trans le_one_two hq)) pos hn fields.andE₁.eqSymm reduced (.impI ?_)
  let Δ := lt e prec :: Γ
  have below : Δ ⊢[PRAAx] lt e prec := Prf.hyp0
  have live := (minimum_valuation_position_live p prec d Z n dPos hn).andE₂
  have nz := minimum_normalized_coordinate_nonzero_below_cap p prec d Z n pos.wk dPos.wk hn.wk below
  have nonzero : Δ ⊢[PRAAx] neg (packResidueVector p D X ≐ zero) :=
    repacked_word_nonzero p D X (rem r d) pos.wk (lt_congr (.eqRefl (rem r d)) dEq.wk live.wk) nz
  exact prime_action_injective_of_irreducible q p (pw p H) D F S X hq.wk hp.wk pLeq.wk
    multiple.wk hpc.wk hD.wk hF.wk accepted.wk nonzero

/-- The same live pivot for the prescribed polynomial and the
original source column, once its prime-word search has succeeded. -/
theorem monic_prescribed_source_pivot_live (p D S A c n H : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] le one n)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let Z := sourceColumn A n c
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one Z n) →
    (Γ ⊢[PRAAx] lt (choosePivot P C Z n) n) :=
  monic_lifted_source_pivot_live p D (firstMonicIrreducibleWord p D) S A c n H hpc hD found
    (first_monic_irreducible_word_passes p D found) hn

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrescribedPivot
