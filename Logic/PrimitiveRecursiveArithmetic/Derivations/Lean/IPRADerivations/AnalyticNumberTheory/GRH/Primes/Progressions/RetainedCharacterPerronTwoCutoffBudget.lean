import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronTwoCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedComparatorHarmonicRetiming

/-! Separate the literal two-cutoff error payments and compute a common
character clock that costs one harmonic allowance unit. -/

set_option autoImplicit false
set_option maxHeartbeats 880000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronTwoCutoffBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (count)
open PrimePowerCutoffTable (retainedCount)
open ComparatorHarmonicProgressions (harmonicUnit)
open RetainedCharacterPerronAggregate (rowBudget)
open RetainedComparatorHarmonicCutoff (rowErrorDenominator)
open RetainedCharacterPerronTwoCutoff (perronValue aggregateDenominator aggregateError twoCutoffError harmonic_gap_of_centered_pair)
open RetainedComparatorHarmonicRetiming (comparator_harmonic_geometry)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedPrimePowerEulerName (clock charClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact unsmoothing and factorial-mesh numerators, with the actual
character multiplicity and the doubled smaller cutoff. -/
def finiteRowsNumerator (s y h₁ h₂ q D : PTm n) : PTm n :=
  let X := two*y
  count q*(rowBudget s X h₂ X D+two*rowBudget s y h₁ X D)

def finiteRowsDenominator (s y D : PTm n) : PTm n := num 64*rowErrorDenominator (clock s) (two*y) D

/-- Total prime-power row factor multiplying the dyadic column error. -/
def orthogonalityMass (y D : PTm n) : PTm n :=
  let X := two*y
  (retainedCount X+two*retainedCount y)*harmonicDyadicHorizon X D

/-- Compute the required dyadic precision from the actual cutoff tables. -/
def orthogonalityClock (y D : PTm n) : PTm n := succ (binaryLength (orthogonalityMass y D))

private theorem error_expand (s y h₁ h₂ q D r A B : PTm n) :
    let N := finiteRowsNumerator s y h₁ h₂ q D
    let F := finiteRowsDenominator s y D
    let U := pw two r
    Γ ⊢[PRAAx] twoCutoffError s y h₁ h₂ q D r A B ≐
      (N*U+orthogonalityMass y D*F)*B+A*(F*U) := by
  unfold twoCutoffError aggregateError aggregateDenominator finiteRowsNumerator finiteRowsDenominator orthogonalityMass
  ipra_ring

/-- The exact two-cutoff payment follows from the two remaining
analytic and finite-row payments and a computed dyadic clock. -/
theorem two_cutoff_payment (s y h₁ h₂ q D A B T₁ T₂ T : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hD : Γ ⊢[PRAAx] le one D)
    (analytic : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (A*F) (B*(succ (count q)*(T₁*U))))
    (rows : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (finiteRowsNumerator s y h₁ h₂ q D*F) (finiteRowsDenominator s y D*(succ (count q)*(T₂*U))))
    (allowance : Γ ⊢[PRAAx] le (T₁+T₂+one) T) :
    let X := two*y
    let r := orthogonalityClock y D
    let F := fact (harmonicDyadicHorizon X D)
    let C := succ (count q)
    Γ ⊢[PRAAx] le (twoCutoffError s y h₁ h₂ q D r A B*F)
      ((aggregateDenominator s X D r*B)*(C*(T*harmonicUnit X D))) := by
  let X := two*y
  let r := orthogonalityClock y D
  let F := fact (harmonicDyadicHorizon X D)
  let U := harmonicUnit X D
  let C := succ (count q)
  let N := finiteRowsNumerator s y h₁ h₂ q D
  let E := finiteRowsDenominator s y D
  let R := pw two r
  let K := orthogonalityMass y D
  have hX : Γ ⊢[PRAAx] le two X :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hy)
  have mesh := comparator_harmonic_geometry two X D Common.one_le_two hX hD
  have half : Γ ⊢[PRAAx] le F (two*U) := (harmonic_dyadic_unit_bounds mesh.andE₁ mesh.andE₂).andE₁
  have hK : Γ ⊢[PRAAx] le (two*K) R :=
    le_congr (.eqRefl _) ((pw_succ two (binaryLength K)).eqTrans (mul_comm _ _)).eqSymm
      (mul_le_mul_left two ((binary_length_correct (Γ := Γ) K).andE₁))
  have hC : Γ ⊢[PRAAx] le U (C*U) :=
    le_congr (one_mul U) (.eqRefl _) (mul_le_mul_right U (Common.one_le_succ (count q)))
  have orth : Γ ⊢[PRAAx] le (K*F) (R*(C*U)) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left K half))
      (le_trans (mul_le_mul_right U hK) (mul_le_mul_left R hC))
  have payOrtho : Γ ⊢[PRAAx] le ((K*E)*B*F) ((E*R*B)*(C*U)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (E*B) orth)
  have hRows : Γ ⊢[PRAAx] le (N*F) (E*(C*(T₂*U))) := rows
  have payRows : Γ ⊢[PRAAx] le ((N*R)*B*F) ((E*R*B)*(C*(T₂*U))) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (R*B) hRows)
  have hAnalytic : Γ ⊢[PRAAx] le (A*F) (B*(C*(T₁*U))) := analytic
  have payAnalytic : Γ ⊢[PRAAx] le (A*(E*R)*F) ((E*R*B)*(C*(T₁*U))) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (E*R) hAnalytic)
  have split : Γ ⊢[PRAAx] (N*R)*B*F+(K*E)*B*F+A*(E*R)*F ≐ ((N*R+K*E)*B+A*(E*R))*F := by ipra_ring
  have paySum : Γ ⊢[PRAAx] le (twoCutoffError s y h₁ h₂ q D r A B*F) ((E*R*B)*(C*((T₁+T₂+one)*U))) :=
    le_congr (split.eqTrans (congrMul (error_expand s y h₁ h₂ q D r A B).eqSymm (.eqRefl F))) (by ipra_ring)
      (add_le_add₂ (add_le_add₂ payRows payOrtho) payAnalytic)
  exact le_trans paySum (mul_le_mul_left (E*R*B) (mul_le_mul_left C (mul_le_mul_right U allowance)))

/-- At the computed orthogonality precision, the literal signed
progression gap needs only the two stated remaining payments and room
for one harmonic allowance unit. -/
theorem harmonic_gap_of_reserved_pair (s y h₁ h₂ q D A B T₁ T₂ T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le one y)
    (hh₁ : Γ ⊢[PRAAx] le one h₁) (hh₂ : Γ ⊢[PRAAx] le one h₂)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q (orthogonalityClock y D))) (charClock s))
    (center : let X := two*y
      let small := perronValue s y h₁ q X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s X h₂ q X D) (qadd small small) A B)
    (analytic : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (A*F) (B*(succ (count q)*(T₁*U))))
    (rows : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (finiteRowsNumerator s y h₁ h₂ q D*F) (finiteRowsDenominator s y D*(succ (count q)*(T₂*U))))
    (allowance : Γ ⊢[PRAAx] le (T₁+T₂+one) T) :
    Γ ⊢[PRAAx] ComparatorHarmonicProgressions.harmonicProgressionGap D y q T :=
  harmonic_gap_of_centered_pair s y h₁ h₂ q D (orthogonalityClock y D) A B T hq hy hh₁ hh₂ hD hB hc center
    (two_cutoff_payment s y h₁ h₂ q D A B T₁ T₂ T hy hD analytic rows allowance)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronTwoCutoffBudget
