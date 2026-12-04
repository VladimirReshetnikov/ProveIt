import IPRADerivations.AnalyticNumberTheory.GRH.RetainedRightScheduledQuotientComparison
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedRightOriginalLogDerivative

/-! Quantitative comparison of the literal scheduled right quotient with the original Euler observation. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightScheduledEulerQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (product_distance)
open GaussianNameEquivalence (cross_to_diagonal diagonal_at)
open GaussianNameRingLaws (negativeData negativeF negative_sample_error)
open GaussianNamedSmallPerturbationTransport (productClock product_at recode_fixed)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalLowerBounds (lower name_lower)
open GaussianRationalMetric (distanceBounded qnegative qnegative_canonical)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr reciprocal reciprocal_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qzero_add)
open GaussianRootSchedule (binaryLength binary_length_correct)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedRightNamedEulerDerivative (dirichletVertex eulerVertex)
open RetainedRightNamedLogDerivative (logarithmicDerivativeData logarithmicDerivativeF)
open RetainedRightOrdinateDifference (right_vertex_admitted)
open RetainedRightOriginalLogDerivative (original_logarithmic_derivative_euler_cross)
open RetainedRightRawApartness (raw_lower)
open RetainedRightScheduledQuotientComparison (scheduled_quotient_against_observations)
open RetainedRightStridedPrefixDifference (rawVertex right_vertex_source)
open RetainedRightTaylorDerivativeCofinality (derivativeClock)
open RetainedRightTaylorDerivativeName (sample source)
open RetainedRightTaylorDerivativeStability (derivative)
open RetainedTaylorEvaluationName (scheduled)
open RetainedTaylorUniformDerivativeBound (derivativeCap scheduled_derivative_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This uniform numerator pays the scheduled quotient and both
canonical observations, with no dependence on the right vertex. -/
def comparisonCost (q J : PTm n) : PTm n := num 29+num 448*derivativeCap q J

private theorem observation_quotient_against_name (s q o J S H j : PTm n)
    (h : Γ ⊢[PRAAx] source q o J S H j) (hs : Γ ⊢[PRAAx] le (num 6) s) :
    Γ ⊢[PRAAx] distanceBounded (quotient (sample s q o J S H j) (rawVertex s q o S H j))
      (ap2 logarithmicDerivativeF s (logarithmicDerivativeData q o J S H j (num 3)))
      (num 8+num 64*derivativeCap q J) (unit s) := by
  let D := RetainedRightTaylorDerivativeName.nameF
  let R := RawCharacterStridedName.nameF
  let I := GaussianNameReciprocal.nameF R
  let d := RetainedRightTaylorDerivativeName.data q o J S H j
  let y := dirichletVertex q o S H j
  let x := GaussianNameReciprocal.nameData (num 3) y
  let p := productClock D I d x s
  let k := exponent (GaussianNameReciprocal.modulus (num 3)) p
  let t := k+GaussianNameReciprocal.anchor (num 3)
  have hq := h.andE₁.andE₁
  have ho := h.andE₁.andE₂
  have hS := h.andE₂.andE₁
  have hj := le_of_lt h.andE₂.andE₂.andE₁
  have hH := h.andE₂.andE₂.andE₂
  have hp : Γ ⊢[PRAAx] le s p := le_add_right _ _
  have ht : Γ ⊢[PRAAx] le s t := le_trans hp
    (le_trans (show Γ ⊢[PRAAx] le p k from le_add_right _ _) (le_add_right _ _))
  have hu := unit_positive (Γ := Γ) s
  have h5 := le_trans (le_succ_self (num 5)) hs
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have rawSrc := right_vertex_source q o S H j hq ho hS hj
  have base := RawCharacterStridedName.sample_at (Γ := Γ) s q o (two*S) S j (S*H) S H (num 16)
  have later := RawCharacterStridedName.sample_at (Γ := Γ) t q o (two*S) S j (S*H) S H (num 16)
  have nearRaw : Γ ⊢[PRAAx] distanceBounded (rawVertex s q o S H j) (rawVertex t q o S H j) one (unit s) :=
    distance_symmetric _ _ _ _ hu
      (distance_congr later.eqSymm base.eqSymm (.eqRefl _) (.eqRefl _)
        (RawCharacterStridedName.later_sample s t q o (two*S) S j (S*H) S H (num 16) rawSrc ht))
  have loBase := name_lower (rawVertex s q o S H j) one (num 8) (le_refl one) h8
    (raw_lower s q o S H j hq ho hS hj h5)
  have loLater := name_lower (rawVertex t q o S H j) one (num 8) (le_refl one) h8
    (raw_lower t q o S H j hq ho hS hj (le_trans h5 ht))
  have inverseRead : Γ ⊢[PRAAx] ap2 I p x ≐ reciprocal (rawVertex t q o S H j) :=
    (GaussianNameReciprocal.name_at R (num 3) y p).eqTrans (recode_fixed _ (reciprocal_canonical _))
  have nearReciprocal := distance_congr (.eqRefl _) inverseRead.eqSymm
    (by ipra_ring : Γ ⊢[PRAAx] num 8*num 8*one ≐ num 64) (.eqRefl _)
    (GaussianNameReciprocal.inverse_distance_two _ _ _ _ _ _ h8 h8 hu loBase loLater nearRaw)
  have laterDer := RetainedRightTaylorDerivativeName.sample_at (Γ := Γ) p q o J S H j
  have nearDerivative := distance_congr (.eqRefl _) laterDer.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ hu (RetainedRightTaylorDerivativeName.sample_later s p q o J S H j h hp))
  have derCap := bound_congr laterDer.eqSymm (.eqRefl _) (.eqRefl _)
    (scheduled_derivative_bounded q o J (derivativeClock p q J S H) _
      (Common.pos_of_one_le hq) ho (right_vertex_admitted J S H j hS hj hH).andE₂)
  have recCap := GaussianNameReciprocal.inverse_bound _ _ h8 loBase
  exact distance_congr (.eqRefl _) (product_at D I d x s).eqSymm (by ipra_ring) (.eqRefl _)
    (product_distance _ _ _ _ _ _ _ _ _ hu nearDerivative nearReciprocal recCap derCap)

/-- The original scheduled quotient compares with the negative literal
Euler name sample, with a numerator uniform over the original right edge. -/
theorem scheduled_quotient_against_euler_sample (s q o J k S H j : PTm n)
    (h : Γ ⊢[PRAAx] source q o J S H j)
    (hs : Γ ⊢[PRAAx] le (num 6) s)
    (hk : Γ ⊢[PRAAx] le (derivativeClock s q J S H) k) :
    let z := centeredVertex J S H (two*S) j
    let value := scheduled q o J k z
    Γ ⊢[PRAAx] lower value one (num 16) ⋏
      distanceBounded (quotient (derivative q o J k z) value)
        (qnegative (ap2 RetainedPrimePowerEulerName.nameF s (eulerVertex q o S H j)))
        (comparisonCost q J) (unit s) := by
  intro z value
  let E := RetainedPrimePowerEulerName.nameF
  let e := eulerVertex q o S H j
  let d := logarithmicDerivativeData q o J S H j (num 3)
  have edge := scheduled_quotient_against_observations s q o J k S H j
    h.andE₁.andE₁ h.andE₁.andE₂ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂ hs hk
  have hu := unit_positive (Γ := Γ) s
  have near := observation_quotient_against_name s q o J S H j h hs
  have cross := original_logarithmic_derivative_euler_cross q o J S H j h
  have diag := diagonal_at logarithmicDerivativeF (negativeF E) d (negativeData e) s
    (cross_to_diagonal _ _ _ _ cross)
  have eReg := RetainedPrimePowerEulerName.name_pointCN q o j (S*H) S
    (.andI h.andE₁.andE₁ (.andI h.andE₁.andE₂ h.andE₂.andE₁))
  have sign := distance_congr (.eqRefl _)
    (qzero_add _ (qnegative_canonical (ap2 E s e))) (.eqRefl _) (.eqRefl _)
    (negative_sample_error E e s eReg)
  have total := distance_triangle_same _ _ _ _ _ _ hu
    (distance_triangle_same _ _ _ _ _ _ hu edge.andE₂ near)
    (distance_triangle_same _ _ _ _ _ _ hu diag sign)
  exact .andI edge.andE₁ (distance_congr (.eqRefl _) (.eqRefl _)
    (by dsimp only [comparisonCost,GaussianNameRingLaws.three]; ipra_ring) (.eqRefl _) total)

/-- A common precision floor pays the quotient comparison to the
requested dyadic tolerance on every active right vertex. -/
def observationPrecision (r q J : PTm n) : PTm n := r+num 6+binaryLength (comparisonCost q J)

theorem scheduled_quotient_euler_dyadic (r q o J k S H j : PTm n)
    (h : Γ ⊢[PRAAx] source q o J S H j)
    (hk : Γ ⊢[PRAAx] le (derivativeClock (observationPrecision r q J) q J S H) k) :
    let s := observationPrecision r q J
    let z := centeredVertex J S H (two*S) j
    let value := scheduled q o J k z
    Γ ⊢[PRAAx] lower value one (num 16) ⋏
      distanceBounded (quotient (derivative q o J k z) value)
        (qnegative (ap2 RetainedPrimePowerEulerName.nameF s (eulerVertex q o S H j))) one (unit r) := by
  intro s z value
  let b := binaryLength (comparisonCost q J)
  have s6 : Γ ⊢[PRAAx] le (num 6) s := le_trans (le_add_left _ r) (le_add_right _ b)
  have near := scheduled_quotient_against_euler_sample s q o J k S H j h s6 hk
  have boundB := (binary_length_correct (Γ := Γ) (comparisonCost q J)).andE₁
  have enough : Γ ⊢[PRAAx] le (r+b) s :=
    le_of_eq_add (d := num 6) (by dsimp only [s,observationPrecision]; ipra_ring)
  have pay : Γ ⊢[PRAAx] le (comparisonCost q J*unit r) (one*unit s) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (mul_le_mul_right (unit r) boundB)
      (le_congr ((pw_add two r b).eqTrans (mul_comm _ _)) (.eqRefl _)
        (unit_monotone enough)))
  exact .andI near.andE₁
    (distance_radius_mono _ _ _ _ one (unit r) (unit_positive s) (unit_positive r) pay near.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightScheduledEulerQuotient
