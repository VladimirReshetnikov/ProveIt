import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronAggregate
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianRadiusIntegerGap

/-! Combine the actual Perron aggregates at the two comparator cutoffs
and clear their shared harmonic denominator into the signed integer gap. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronTwoCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianRationalHorner (qadd positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_scale distance_triangle_same)
open GaussianNameArithmetic (sum_distance)
open GammaEulerMesh (factorial_positive)
open GeneratedExponentTables (count)
open PrimePowerCutoffTable (retainedCount)
open ComparatorHarmonicProgressions (harmonicWeight harmonicUnit)
open RetainedCharacterPerronAggregate (nonprincipalAverageSum principalRow rowBudget average_sum_against_progression)
open RetainedComparatorHarmonicCutoff (rowErrorDenominator row_error_denominator_positive)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedPrimePowerEulerName (clock charClock)
open GaussianRadiusIntegerGap (scaled_radius_gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal one-cutoff aggregate used by the signed comparison. -/
def perronValue (s y h q X D : PTm n) : PTm n :=
  qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D)

/-- The common error denominator of the actual two Perron aggregates,
before adding a centered analytic error. -/
def aggregateDenominator (s X D r : PTm n) : PTm n := (num 64*rowErrorDenominator (clock s) X D)*pw two r

/-- Preserve both actual finite error contributions at the supplied cutoff. -/
def aggregateError (s y h q X D r : PTm n) : PTm n :=
  (count q*rowBudget s y h X D)*pw two r+
    (retainedCount y*harmonicDyadicHorizon X D)*(num 64*rowErrorDenominator (clock s) X D)

/-- The error of the original two-cutoff comparison after including the
centered bound with numerator A and denominator B. -/
def twoCutoffError (s y h₁ h₂ q D r A B : PTm n) : PTm n :=
  let X := two*y
  let e₁ := aggregateError s y h₁ q X D r
  let e₂ := aggregateError s X h₂ q X D r
  (e₂+two*e₁)*B+A*aggregateDenominator s X D r

private theorem cutoff_range (y : PTm n) : Γ ⊢[PRAAx] le y (two*y) :=
  le_congr (one_mul y) (.eqRefl _) (mul_le_mul_right y Common.one_le_two)

private theorem aggregate_pos (s X D r : PTm n) (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (aggregateDenominator s X D r) :=
  positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 63))
    (row_error_denominator_positive (clock s) X D hX hD)) (unit_positive r)

/-- At the exact common comparator mesh, pay the two finite cutoff errors
and a centered analytic bound on their actual Perron aggregates. -/
theorem two_cutoff_distance (s y h₁ h₂ q D r A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le one y)
    (hh₁ : Γ ⊢[PRAAx] le one h₁) (hh₂ : Γ ⊢[PRAAx] le one h₂) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q r)) (charClock s))
    (center : let X := two*y
      let small := perronValue s y h₁ q X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s X h₂ q X D) (qadd small small) A B) :
    let X := two*y
    let M := harmonicDyadicMesh X D
    let F := fact (harmonicDyadicHorizon X D)
    let C := succ (count q)
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (C*harmonicWeight M F X q) F)
      (radiusPoint (C*(two*harmonicWeight M F y q)) F)
      (twoCutoffError s y h₁ h₂ q D r A B) (aggregateDenominator s X D r*B) := by
  let X := two*y
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let F := fact L
  let C := succ (count q)
  let P := aggregateDenominator s X D r
  let U := harmonicWeight M F y q
  let V := harmonicWeight M F X q
  let small := perronValue s y h₁ q X D
  let large := perronValue s X h₂ q X D
  let u := radiusPoint (C*U) F
  let v := radiusPoint (C*V) F
  let E₁ := aggregateError s y h₁ q X D r
  let E₂ := aggregateError s X h₂ q X D r
  have hyX : Γ ⊢[PRAAx] le y X := cutoff_range y
  have hX := le_trans hy hyX
  have hP := aggregate_pos s X D r hX hD
  have hPB := positive_product _ _ hP hB
  have h₁ : Γ ⊢[PRAAx] distanceBounded small u E₁ P :=
    average_sum_against_progression s y h₁ q X D r hq hh₁ hy hyX hD hc
  have h₂ : Γ ⊢[PRAAx] distanceBounded large v E₂ P :=
    average_sum_against_progression s X h₂ q X D r hq hh₂ hX (le_refl X) hD hc
  have up : Γ ⊢[PRAAx] distanceBounded v large (E₂*B) (P*B) :=
    distance_radius_scale hP hB (distance_symmetric _ _ _ _ hP h₂)
  have mid : Γ ⊢[PRAAx] distanceBounded large (qadd small small) (A*P) (P*B) :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm B P) (distance_radius_scale hB hP center)
  have down : Γ ⊢[PRAAx] distanceBounded (qadd small small) (qadd u u) ((E₁+E₁)*B) (P*B) :=
    distance_radius_scale hP hB (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hP h₁ h₁)
  have total := distance_triangle_same _ _ _ _ _ _ hPB (distance_triangle_same _ _ _ _ _ _ hPB up mid) down
  have double : Γ ⊢[PRAAx] qadd u u ≐ radiusPoint (C*(two*U)) F :=
    (radius_add_same (C*U) (C*U) F (factorial_positive L)).eqTrans (radius_congr (by ipra_ring) (.eqRefl F))
  have error : Γ ⊢[PRAAx] E₂*B+A*P+(E₁+E₁)*B ≐ (E₂+two*E₁)*B+A*P := by ipra_ring
  exact distance_congr (.eqRefl v) double error (.eqRefl _) total

/-- Pay the exact comparator allowance using one centered analytic
bound on the literal Perron pair and the two verified aggregate errors. -/
theorem harmonic_gap_of_centered_pair (s y h₁ h₂ q D r A B T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le one y)
    (hh₁ : Γ ⊢[PRAAx] le one h₁) (hh₂ : Γ ⊢[PRAAx] le one h₂) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q r)) (charClock s))
    (center : let X := two*y
      let small := perronValue s y h₁ q X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s X h₂ q X D) (qadd small small) A B)
    (pay : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let C := succ (count q)
      Γ ⊢[PRAAx] le (twoCutoffError s y h₁ h₂ q D r A B*F)
        ((aggregateDenominator s X D r*B)*(C*(T*harmonicUnit X D)))) :
    Γ ⊢[PRAAx] ComparatorHarmonicProgressions.harmonicProgressionGap D y q T := by
  let X := two*y
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let F := fact L
  let C := succ (count q)
  let P := aggregateDenominator s X D r
  have hP := aggregate_pos s X D r (le_trans hy (cutoff_range y)) hD
  exact scaled_radius_gap (harmonicWeight M F X q) (two*harmonicWeight M F y q)
    C F (twoCutoffError s y h₁ h₂ q D r A B) (P*B) (T*harmonicUnit X D)
    (Common.one_le_succ _) (factorial_positive L) (positive_product P B hP hB)
    (two_cutoff_distance s y h₁ h₂ q D r A B hq hy hh₁ hh₂ hD hB hc center) pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronTwoCutoff
