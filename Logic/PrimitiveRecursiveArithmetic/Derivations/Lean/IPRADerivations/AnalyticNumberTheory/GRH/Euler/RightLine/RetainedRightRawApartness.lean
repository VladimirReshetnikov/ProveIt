import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightStridedPrefixDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-! A closed fractional margin for the original raw Dirichlet name at
each retained right-edge vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightRawApartness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation)
open GeneratedExponentTables (count)
open RetainedRightStridedPrefixDifference (rawVertex right_vertex_source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact original late sample is within 425/576 of the unit
first term at real coordinate two. -/
theorem raw_late_near_unit (s q ordinal S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hs : Γ ⊢[PRAAx] le (num 26) s) :
    Γ ⊢[PRAAx] distanceBounded (rawVertex s q ordinal S H j) qone (num 425) (num 576) := by
  have src := right_vertex_source q ordinal S H j hq ho hS hj
  have tail := RawCharacterRightStripTail.named_against_first s q ordinal (two*S) S j (S*H) S H (num 16)
    src (le_refl _) hs
  exact distance_congr (.eqRefl _)
    (ChangedLevelPrimeIdentity.prime_sample_one q ordinal _ _ _ (two*S) S j (S*H) S
      (Common.pos_of_one_le hq) ho) (.eqRefl _) (.eqRefl _) tail

/-- The raw sample at every stage from five onward differs from one
by at most seven eighths. -/
theorem raw_near_unit (s q ordinal S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hs : Γ ⊢[PRAAx] le (num 5) s) :
    Γ ⊢[PRAAx] distanceBounded (rawVertex s q ordinal S H j) qone (num 7) (num 8) := by
  let t := s+num 26
  let D : PTm n := num 1152
  have src := right_vertex_source q ordinal S H j hq ho hS hj
  have su := unit_positive (Γ := Γ) s
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ (num 1151)
  have ht : Γ ⊢[PRAAx] le (num 26) t := le_add_left _ _
  have hst : Γ ⊢[PRAAx] le s t := le_add_right _ _
  have prev : Γ ⊢[PRAAx] distanceBounded (rawVertex t q ordinal S H j)
      (rawVertex s q ordinal S H j) one (unit s) :=
    distance_congr
      (RawCharacterStridedName.sample_at t q ordinal (two*S) S j (S*H) S H (num 16)).eqSymm
      (RawCharacterStridedName.sample_at s q ordinal (two*S) S j (S*H) S H (num 16)).eqSymm
      (.eqRefl _) (.eqRefl _)
      (RawCharacterStridedName.later_sample s t q ordinal (two*S) S j (S*H) S H (num 16) src hst)
  have h32 : Γ ⊢[PRAAx] le (num 32) (unit s) :=
    le_congr (pw_numeral 2 5) (.eqRefl _) (unit_monotone hs)
  have a : Γ ⊢[PRAAx] distanceBounded (rawVertex s q ordinal S H j)
      (rawVertex t q ordinal S H j) (num 36) D :=
    distance_radius_mono _ _ _ _ _ _ su hD
      (le_congr (by unfold D; ipra_ring) (.eqRefl _) (mul_le_mul_left (num 36) h32))
      (distance_symmetric _ _ _ _ su prev)
  have b : Γ ⊢[PRAAx] distanceBounded (rawVertex t q ordinal S H j) qone (num 850) D :=
    distance_radius_mono _ _ _ _ _ _ (Common.one_le_succ (num 575)) hD
      (le_of_eq_add (d := zero) (by unfold D; ipra_ring))
      (raw_late_near_unit t q ordinal S H j hq ho hS hj ht)
  exact distance_radius_mono _ _ _ _ _ _ hD (Common.one_le_succ (num 7))
    (le_of_eq_add (d := num 976) (by unfold D; ipra_ring))
    (distance_triangle_same _ _ _ _ _ _ hD a b)

/-- A uniform fractional lower bound for every original coarse sample
used after the apartness anchor. -/
theorem raw_lower (s q ordinal S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hs : Γ ⊢[PRAAx] le (num 5) s) :
    Γ ⊢[PRAAx] lower (rawVertex s q ordinal S H j) one (num 8) := by
  let V := rawVertex s q ordinal S H j
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have oneLower : Γ ⊢[PRAAx] lower (qone : PTm n) one one :=
    lower_from_representation qone ComplexLogarithmRemainder.oneCode one one one
      (le_refl _) (le_refl _) (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))
      (le_congr (by ipra_ring) ((congrMul (one_mul one) ComplexLogarithmRemainder.normSq_one).eqTrans
        (one_mul _)).eqSymm (le_refl _))
  have near := distance_symmetric V qone (num 7) (num 8) h8
    (raw_near_unit s q ordinal S H j hq ho hS hj hs)
  have apart := GaussianRationalWeightedApartness.lower_after_relative_error qone V one one (num 7)
    (le_refl _) (Common.one_le_succ (num 6)) oneLower
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring) near)
  exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) apart

/-- The canonical raw Dirichlet name has the named reciprocal's
apartness witness three at each original Re=2 vertex. -/
theorem raw_apart (q ordinal S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H))) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.apart RawCharacterStridedName.nameF (num 3)
      (RetainedFullReportEvaluatorAgreement.rawData q ordinal (two*S) S j (S*H) S H) := by
  let y := RetainedFullReportEvaluatorAgreement.rawData q ordinal (two*S) S j (S*H) S H
  have hAt : Γ ⊢[PRAAx] GaussianNameReciprocal.anchor (num 3) ≐ num 5 := by
    unfold GaussianNameReciprocal.anchor
    ipra_ring
  have hDen : Γ ⊢[PRAAx] num 8 ≐ unit (num 3) := (pw_numeral 2 3).eqSymm
  exact lower_congr (congrAp2 RawCharacterStridedName.nameF hAt.eqSymm (.eqRefl y))
    (.eqRefl _) hDen (raw_lower (num 5) q ordinal S H j hq ho hS hj (le_refl _))

/-- A ready-to-use reciprocal certificate for the actual original
right-edge Dirichlet name. -/
theorem raw_reciprocal_input (q ordinal S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H))) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.input RawCharacterStridedName.nameF (num 3)
      (RetainedFullReportEvaluatorAgreement.rawData q ordinal (two*S) S j (S*H) S H) :=
  .andI (RawCharacterStridedName.name_pointCN q ordinal (two*S) S j (S*H) S H (num 16)
    (right_vertex_source q ordinal S H j hq ho hS hj)) (raw_apart q ordinal S H j hq ho hS hj)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightRawApartness
