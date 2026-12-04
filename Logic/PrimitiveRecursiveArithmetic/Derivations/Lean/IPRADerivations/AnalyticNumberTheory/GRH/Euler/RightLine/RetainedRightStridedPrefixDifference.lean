import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightOrdinateDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterPrunedSampling
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! The adjacent original strided observations on Re=2 agree with the
short raw prefix quotient at the same two vertices and common clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightStridedPrefixDifference

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianFastValueCut (distance_difference_same)
open GeneratedExponentTables (count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RawCharacterPrunedSampling
  (shortCutoff shortPrefix inputPrecision stridedComparisonCost strided_name_against_prefix)
open RetainedWideVertexAgreement (vertex_ordinate_bound)
open RetainedRightOrdinateDifference (inverseOrdinateStep inverse_ordinate_step_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawVertex (u q ordinal S H j : PTm n) : PTm n :=
  ap2 RawCharacterStridedName.nameF u
    (RawCharacterStridedName.data q ordinal (two*S) S j (S*H) S H (num 16))

def prefixVertex (X q ordinal c K p S H j : PTm n) : PTm n :=
  shortPrefix X q ordinal c K p (two*S) S j (S*H) S

/-- The actual strided raw name is admissible at every original
right-edge vertex, including the two endpoints. -/
theorem right_vertex_source (q ordinal S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H))) :
    Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal (two*S) S j (S*H) S H (num 16) := by
  have real : Γ ⊢[PRAAx] le S ((two*num 16)*(two*S)) :=
    le_of_eq_add (d := num 63*S) (by ipra_ring)
  exact .andI hq (.andI hi (.andI hS (.andI real (.andI hS
    (.andI (vertex_ordinate_bound S H j hS hj) (Common.one_le_succ (num 15)))))))

theorem raw_at_short_vertex (u t q ordinal c K p S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hut : Γ ⊢[PRAAx] le u t) (hStart : Γ ⊢[PRAAx] le H (shortCutoff q (num 16*t)))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (inputPrecision u (shortCutoff q (num 16*t)))) c)
    (hK : Γ ⊢[PRAAx] le (inputPrecision u (shortCutoff q (num 16*t))) K)
    (hp : Γ ⊢[PRAAx] le (inputPrecision u (shortCutoff q (num 16*t))) p) :
    Γ ⊢[PRAAx] distanceBounded (rawVertex u q ordinal S H j)
      (prefixVertex (shortCutoff q (num 16*t)) q ordinal c K p S H j) (stridedComparisonCost q H (num 16)) (unit u) :=
  strided_name_against_prefix u t q ordinal c K p (two*S) S j (S*H) S H (num 16)
    (right_vertex_source q ordinal S H j hq hi hS hj) hut hStart hc hK hp

/-- At an actual edge j→j+1, the original complex ordinate quotient
pays the two vertex errors scaled by the exact inverse mesh step. -/
theorem raw_difference_at_short_prefix (u t q ordinal c K p S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] lt j (two*(S*H)))
    (hut : Γ ⊢[PRAAx] le u t) (hStart : Γ ⊢[PRAAx] le H (shortCutoff q (num 16*t)))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (inputPrecision u (shortCutoff q (num 16*t)))) c)
    (hK : Γ ⊢[PRAAx] le (inputPrecision u (shortCutoff q (num 16*t))) K)
    (hp : Γ ⊢[PRAAx] le (inputPrecision u (shortCutoff q (num 16*t))) p) :
    let X := shortCutoff q (num 16*t)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (inverseOrdinateStep S)
        (qsub (rawVertex u q ordinal S H (succ j)) (rawVertex u q ordinal S H j)))
      (qmul (inverseOrdinateStep S)
        (qsub (prefixVertex X q ordinal c K p S H (succ j)) (prefixVertex X q ordinal c K p S H j)))
      ((two*S)*stridedComparisonCost q H (num 16)) (unit u) := by
  have high := raw_at_short_vertex u t q ordinal c K p S H (succ j) hq hi hS hj hut hStart hc hK hp
  have low := raw_at_short_vertex u t q ordinal c K p S H j hq hi hS (le_of_lt hj) hut hStart hc hK hp
  have hU := unit_positive (Γ := Γ) u
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_mul_left_one hU (inverse_ordinate_step_bound S)
      (distance_difference_same _ _ _ _ _ _ _ hU high low))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightStridedPrefixDifference
