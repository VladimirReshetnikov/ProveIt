import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterCorrectedFold
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicCycle

/-!
# Outer suffix for the original retained Taylor coefficient

The literal period table need not be mean zero. Pay its exact mean
correction at the two original endpoints and use the shifted Abel bound
for the corrected difference.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorOuterSuffix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterMeanZeroTable (correctedTable corrected_table_terms_distance)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_same)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (block count)
open NonprincipalExponentCoefficient (valueTable)
open NonprincipalOuterCorrectedFold (corrected_scaled_suffix_bound)
open NonprincipalOuterMeanCorrection (scale scaled_coefficient_distance)
open NonprincipalTaylorCoefficientProgram (coefficient)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedCharacterCycle (cycleSum)
open RetainedCharacterDyadicCycle (cyclePrecision cycle_dyadic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def suffixCost (q J : PTm n) : PTm n :=
  one+(two*(q*(pw (num 3) (num 8)+one)))*(num 514*anchor J)

/-- The exact retained coefficient difference at the report outer scale,
with an explicit residual cutoff and payment for the literal mean. -/
theorem retained_scaled_suffix_distance (q b H L c p J j s v : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) (succ H))
    (hClock : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q v)) c)
    (hPay : Γ ⊢[PRAAx] le (((H+q*L)+H)*unit s) (unit v)) :
    let T := entry (block q) b
    let V := valueTable (sndT T) q (fstT T) c
    Γ ⊢[PRAAx] distanceBounded
      (qmul (scale J j) (coefficient V (H+q*L) p q (anchor J) j))
      (qmul (scale J j) (coefficient V H p q (anchor J) j)) (suffixCost q J) (unit s) := by
  let T := entry (block q) b
  let C := sndT T
  let h := fstT T
  let V := valueTable C q h c
  let U := correctedTable C q h c
  let N := H+q*L
  let R : PTm n := pw (num 3) (num 8)
  let P := scale J j
  let raw (m : PTm n) := qmul P (coefficient V m p q (anchor J) j)
  let fixed (m : PTm n) := qmul P (coefficient U m p q (anchor J) j)
  have q1 := Common.one_le_of_pos hq
  have hv := unit_positive (Γ := Γ) v
  have hs := unit_positive (Γ := Γ) s
  have cycle : Γ ⊢[PRAAx] bounded (cycleSum C q h c) (q*one) (unit v) :=
    bounded_radius_mono_same hv (le_congr (.eqRefl _) (Common.mul_one_right q).eqSymm q1)
      (cycle_dyadic q b c v hq hb hClock)
  have char := CorrectedCharacterAbel.retained_original_radius q b c q1 hb
  have tail := corrected_scaled_suffix_bound C q h c p J j H L R one (unit v) s q1 hv hv char cycle hH
  have eq := GaussianRationalRoundedPower.multiplication_difference (Γ := Γ) P
    (coefficient U N p q (anchor J) j) (coefficient U H p q (anchor J) j)
  have corrected := bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) tail
  have rows := corrected_table_terms_distance C q h c one (unit v) q1 hv cycle
  have change (m : PTm n) : Γ ⊢[PRAAx] distanceBounded (raw m) (fixed m) m (unit v) :=
    GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right m) (.eqRefl _)
      (distance_symmetric _ _ _ _ hv
        (scaled_coefficient_distance U V m p q J j one (unit v) hq hv rows))
  have correction := GaussianNamedDifference.difference_distance (raw N) (fixed N) (raw H) (fixed H)
    N H (unit v) hv (change N) (change H)
  have small := distance_radius_mono _ _ _ _ one (unit s) hv hs
    (le_congr (.eqRefl _) (one_mul _).eqSymm hPay) correction
  exact norm_from_distance_same hs small corrected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorOuterSuffix
