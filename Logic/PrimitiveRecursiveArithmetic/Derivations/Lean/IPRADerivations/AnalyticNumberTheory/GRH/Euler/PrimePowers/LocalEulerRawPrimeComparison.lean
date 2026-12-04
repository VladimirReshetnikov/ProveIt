import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerExponentialRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerObservationTable
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RawEulerSampleReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerCorrectionUnitSamples

/-!
# The original Euler observation and the scheduled raw prime sample

The character factors are the same generated row at the same precision.
The exponential factors are compared through their common named harmonic
exponential at the exact report coordinate.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerRawPrimeComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul ofGaussian)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianNameEquivalence (cross_data_congr cross_symm cross_trans cross_diagonal_at cross_refl)
open GaussianGammaFiniteApproximantName (logExponentF logExponentData exponential_input log_exponent_regular)
open LocalEulerObservation (exponential vertexRadius)
open LocalEulerObservationTable (retainedTable retainedTable_entry)
open LocalEulerExponentialRetiming (vertexCode raw_coordinate_eq observationClock report_exponent_input
  exponential_against_named)
open GeneratedExponentTables (count)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RawCharacterRealWeightAgreement (rawClock)
open ChangedLevelCharacterSamples (sample)
open ChangedLevelPrimeFactor (primeSample)
open ComplexQuarticVariation (weightedPhase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original local Taylor observation and original scheduled
phase-bearing weight differ by at most seventeen dyadic units. -/
theorem exponential_against_raw (p K s N S H i j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S))
    (hK : Γ ⊢[PRAAx] le (rawClock p S) K)
    (hClock : Γ ⊢[PRAAx] le (observationClock p N S H i j) s) :
    Γ ⊢[PRAAx] distanceBounded (exponential N s S H i j)
      (weightedPhase K p i S j (S*H) S N) (num 17) (unit p) := by
  let R := N*vertexRadius H
  let z := vertexCode S H i j
  let x := logExponentData z S N
  let f := RawCharacterNamedAnchorExponential.nameF
  let v := RawCharacterNamedAnchorExponential.data N (coordinate i S j (S*H) S)
  let w := RawCharacterNamedAnchorExponential.data N (ofGaussian z S)
  have hLocal := exponential_against_named p s N S H i j hN hS hi hj hClock
  have hv : Γ ⊢[PRAAx] v ≐ w := by
    dsimp only [v,w]
    ipra_congr (RawCharacterNamedAnchorExponential.data (var 0) (var 1) : PTm 2)
      with [.eqRefl _,raw_coordinate_eq S H i j hS]
  have harmonic := cross_data_congr f ComplexPhase.nameF _ _ _ _ hv.eqSymm (.eqRefl _)
    (RawCharacterNamedAnchorExponential.exponential_literal_cross N z S hN)
  have reg := log_exponent_regular z S N hN
  have adjust := GaussianExponentialRadiusIndependence.independent_radii_proper logExponentF logExponentF
    _ R x x (exponential_input _ _ reg) (report_exponent_input N S H i j hN hS hi hj)
    (cross_refl _ _ reg)
  have linked := cross_diagonal_at p (cross_symm _ _ _ _ (cross_trans _ _ _ _ _ _ harmonic adjust))
  have raw := RawCharacterNamedBaseProduct.raw_against_named p K N i S j (S*H) S hN hS hS hK
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) hLocal
      (distance_triangle_same _ _ _ _ _ _ (unit_positive p) linked
        (distance_symmetric _ _ _ _ (unit_positive p) raw)))

/-- The actual retained table slot and raw prime factor have a literal
common character factor at precision two above the table clock. -/
theorem retained_slot_factor (q ordinal s Q S H i j N : PTm n)
    (ht : Γ ⊢[PRAAx] lt N (succ Q)) :
    Γ ⊢[PRAAx] entry (retainedTable q ordinal s Q S H i j) N ≐
      qmul (sample q ordinal (s+two) N) (exponential N s S H i j) :=
  retainedTable_entry q ordinal s Q S H i j N ht

/-- Compare the actual retained Euler observation to the published
prime factor at the aligned character clock. -/
theorem retained_slot_against_raw (q ordinal p K s Q S H i j N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (ht : Γ ⊢[PRAAx] lt N (succ Q)) (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S))
    (hK : Γ ⊢[PRAAx] le (rawClock p S) K)
    (hClock : Γ ⊢[PRAAx] le (observationClock p N S H i j) s) :
    Γ ⊢[PRAAx] distanceBounded (entry (retainedTable q ordinal s Q S H i j) N)
      (primeSample q ordinal (s+two) K p N i S j (S*H) S) (pw (num 3) (num 8)*num 17) (unit p) := by
  let M : PTm n := pw (num 3) (num 8)
  let X := weightedPhase K p i S j (S*H) S N
  let Y := exponential N s S H i j
  let C := sample q ordinal (s+two) N
  let D := unit p
  have hD := unit_positive (Γ := Γ) p
  have err := exponential_against_raw p K s N S H i j hN hS hi hj hK hClock
  have hX : Γ ⊢[PRAAx] bounded X (num 3) one := by
    have hRaw := ComplexQuarticVariation.weighted_phase_bound K p i S j (S*H) S N (.andI hN hS)
    exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (unit_positive K)
      (le_refl one) (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _)
        (mul_le_mul_left (num 3) (rw_le K i S N))) hRaw
  have moved := GaussianNameRingLaws.product_right_error C X Y (num 17) D (num 3) M hD
    (distance_symmetric _ _ _ _ hD err) hX (ChangedLevelSampleProduct.sample_radius q ordinal (s+two) N hq ho)
  exact distance_congr (retained_slot_factor q ordinal s Q S H i j N ht).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ hD moved)

/-- A character radius of 65/64 leaves a strict unit reserve for the
actual prime factor on the report guard. -/
theorem prime_sample_report_reserve (q ordinal c K p N S H i j : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (hS : Γ ⊢[PRAAx] le one S)
    (hGuard : Γ ⊢[PRAAx] le S (num 8*i)) (hp : Γ ⊢[PRAAx] le (num 6) p)
    (hChar : Γ ⊢[PRAAx] bounded (sample q ordinal c N) (num 65) (num 64)) :
    Γ ⊢[PRAAx] bounded (primeSample q ordinal c K p N i S j (S*H) S) (num 63) (num 64) := by
  have h64 : Γ ⊢[PRAAx] le one (num 64) := le_of_eq_add (d := num 63) (by ipra_ring)
  have h32 : Γ ⊢[PRAAx] le one (num 32) := le_of_eq_add (d := num 31) (by ipra_ring)
  have hw := RawEulerSampleReserve.weighted_phase_report_reserve K p i S j (S*H) S N hS hGuard hN hS hp
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (GaussianRationalHorner.positive_product _ _ h64 h32) h64
    (le_of_eq_add (d := num 64) (by ipra_ring))
    (GaussianRationalReciprocal.bounded_product _ _ _ _ _ _ h64 h32 hChar hw)

/-- The source clipping program retains the exact original table slot
when the aligned character sample has the stated near-unit radius. -/
theorem unit_retained_slot_eq (q ordinal p K s Q S H i j N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (ht : Γ ⊢[PRAAx] lt N (succ Q)) (hN : Γ ⊢[PRAAx] le two N) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S))
    (hK : Γ ⊢[PRAAx] le (rawClock p S) K)
    (hClock : Γ ⊢[PRAAx] le (observationClock p N S H i j) s)
    (hGuard : Γ ⊢[PRAAx] le S (num 8*i)) (hp : Γ ⊢[PRAAx] le (num 23) p)
    (hChar : Γ ⊢[PRAAx] bounded (sample q ordinal (s+two) N) (num 65) (num 64)) :
    Γ ⊢[PRAAx] entry (GaussianEulerCorrectionUnitSamples.unitSamples Q
      (retainedTable q ordinal s Q S H i j)) N ≐ entry (retainedTable q ordinal s Q S H i j) N := by
  have htwo : Γ ⊢[PRAAx] le one two := le_succ_self one
  have h64 : Γ ⊢[PRAAx] le one (num 64) := le_of_eq_add (d := num 63) (by ipra_ring)
  have hp6 : Γ ⊢[PRAAx] le (num 6) p :=
    le_trans (le_of_eq_add (d := num 17) (by ipra_ring)) hp
  have raw := prime_sample_report_reserve q ordinal (s+two) K p N S H i j hN hS hGuard hp6 hChar
  have err := retained_slot_against_raw q ordinal p K s Q S H i j N hq ho ht
    (le_trans htwo hN) hS hi hj hK hClock
  have pay : Γ ⊢[PRAAx] le ((pw (num 3) (num 8)*num 17)*num 64) (one*unit p) := by
    have base : Γ ⊢[PRAAx] le ((num 6561*num 17)*num 64) (num 8388608) :=
      le_of_eq_add (d := num 1250240) (by ipra_ring)
    exact le_trans (le_congr (congrMul (congrMul (pw_numeral 3 8).eqSymm (.eqRefl _)) (.eqRefl _))
      (pw_numeral 2 23).eqSymm base)
      (le_congr (.eqRefl _) (one_mul _).eqSymm (pw_le_pw_exp htwo hp))
  have close := GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ one (num 64)
    (unit_positive p) h64 pay err
  have cap := GaussianRationalDistanceOrder.norm_from_distance_same h64 close raw
  have capOne : Γ ⊢[PRAAx] bounded (entry (retainedTable q ordinal s Q S H i j) N) one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ h64 (le_refl one)
      (le_of_eq_add (d := zero) (by ipra_ring)) cap
  exact (GaussianEulerCorrectionUnitSamples.unit_samples_at _ _ _ ht).eqTrans
    (GaussianEulerCorrectionUnitSamples.unit_sample_of_bound _ capOne)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerRawPrimeComparison
