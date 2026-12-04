import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinPhaseAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinSampleReal
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalInverseQuadraticAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference

/-! Cancel the actual finite Machin turn in the retained Perron estimates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronTurnNormalization

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterMachinFullTurnName (fullTurnName)
open CharacterMachinPhaseAlgebra (twiceImaginary full_turn_phase_literal)
open CharacterMachinSampleReal (piNumerator piDenominator pi_sample_positive_readback_three)
open CharacterPiObservation (piSample)
open ComplexLogarithmRemainder (code normSq normSq_code)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianNamedDifference (negative_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd qmul qzero canonical qmul_canonical ofGaussian_represents)
open GaussianRationalInverseQuadraticAlgebra (cancel_nested_product)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower
  reciprocal_identity_of_lower inverse_bound)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalLinearProduct (qadd_commutative)
open GaussianRationalMetric (qnegative qsub distanceBounded bounded)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_negative bounded_product)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr qmul_zero_right qzero_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pi_sample_lower (p a : PTm n) (ha : Γ ⊢[PRAAx] le a (num 3)) :
    Γ ⊢[PRAAx] lower (piSample p) a one := by
  let A := piNumerator p
  let D := piDenominator p
  let C := code (ZT.ofNat A) (ZT.ofNat zero)
  have read := pi_sample_positive_readback_three (Γ := Γ) p
  have hA : Γ ⊢[PRAAx] le (a*D) A :=
    le_trans (mul_le_mul_right D ha) read.andE₂.andE₂
  have norm : Γ ⊢[PRAAx] normSq C ≐ A*A := by
    apply deriveNat
    simp only [C,normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  exact lower_from_representation _ _ _ _ _ read.andE₂.andE₁ (le_refl one) read.andE₁
    (le_congr (by ipra_ring) (norm.eqSymm.eqTrans (by ipra_ring)) (Common.mul_le_mul hA hA))

private theorem twice_imaginary_lower (a : PTm n) (ha : Γ ⊢[PRAAx] le a two) :
    Γ ⊢[PRAAx] lower (twiceImaginary : PTm n) a one := by
  let C := code (ZT.ofNat zero) (ZT.ofNat (two : PTm n))
  have norm : Γ ⊢[PRAAx] normSq C ≐ two*two := by
    apply deriveNat
    simp only [C,normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  exact lower_from_representation _ C one a one (le_refl one) (le_refl one)
    (ofGaussian_represents C one (le_refl one))
    (le_congr (by ipra_ring) (norm.eqSymm.eqTrans (by ipra_ring)) (Common.mul_le_mul ha ha))

private theorem full_turn_lower_product (p z a b : PTm n)
    (ha : Γ ⊢[PRAAx] le a two) (hb : Γ ⊢[PRAAx] le b (num 3)) :
    Γ ⊢[PRAAx] lower (ap2 fullTurnName p z) (a*b) one := by
  have read := (CharacterMachinFullTurnName.name_at (Γ := Γ) p one z (le_refl one)).eqTrans (full_turn_phase_literal p)
  exact lower_congr read.eqSymm (.eqRefl _) (one_mul one)
    (product_lower twiceImaginary (piSample (p+num 3)) a one b one (le_refl one) (le_refl one)
      (twice_imaginary_lower a ha) (pi_sample_lower (p+num 3) b hb))

/-- The actual Machin turn is uniformly away from zero at every clock. -/
theorem full_turn_lower (p z : PTm n) : Γ ⊢[PRAAx] lower (ap2 fullTurnName p z) one one :=
  lower_congr (.eqRefl _) (one_mul one) (.eqRefl _)
    (full_turn_lower_product p z one one Common.one_le_two (Common.one_le_succ (num 2)))

/-- The exact finite full turn has norm at least six at every precision. -/
theorem full_turn_lower_six (p z : PTm n) : Γ ⊢[PRAAx] lower (ap2 fullTurnName p z) (num 6) one :=
  lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (full_turn_lower_product p z two (num 3) (le_refl _) (le_refl _))

/-- Orient and divide a contour value by its literal full-turn sample. -/
def normalizeContour (p z C : PTm n) : PTm n :=
  qmul (reciprocal (ap2 fullTurnName p z)) (qnegative C)

/-- Normalization pays the exact factor six in a finite contour bound. -/
theorem normalized_size (p z C A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded C A B) :
    Γ ⊢[PRAAx] bounded (normalizeContour p z C) A (num 6*B) := by
  have reciprocalBound := inverse_bound _ (num 6) one (Common.one_le_succ (num 5)) (le_refl one)
    (full_turn_lower_six (Γ := Γ) p z)
  exact bound_congr (.eqRefl _) (one_mul A) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ (Common.one_le_succ (num 5)) hB reciprocalBound
      (bounded_negative C A B hB h))

/-- Cancelling the signed full turn preserves the error budget. -/
theorem normalize_contour_distance (p z C A E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] canonical A)
    (near : Γ ⊢[PRAAx] distanceBounded C (qmul (qnegative (ap2 fullTurnName p z)) A) E D) :
    Γ ⊢[PRAAx] distanceBounded (normalizeContour p z C) A E D := by
  let Z := ap2 fullTurnName p z
  let I := reciprocal Z
  have lo := full_turn_lower (Γ := Γ) p z
  have canon : Γ ⊢[PRAAx] canonical Z := by
    have e := (CharacterMachinFullTurnName.name_at (Γ := Γ) p one z (le_refl one)).eqTrans (full_turn_phase_literal p)
    exact GaussianRationalHorner.canonical_congr e (qmul_canonical _ _)
  have sign := (negative_product (qnegative Z) A).eqTrans
    (qmul_congr (negative_involution Z canon) (.eqRefl A))
  have err := distance_congr (.eqRefl _) sign (.eqRefl _) (.eqRefl _)
    (negative_distance C (qmul (qnegative Z) A) E D hD near)
  have inv := inverse_bound Z one one (le_refl one) (le_refl one) lo
  have ident := (qmul_commutative I Z).eqTrans (reciprocal_identity_of_lower Z one one (le_refl one) (le_refl one) lo)
  exact distance_congr (.eqRefl _) (cancel_nested_product I Z A hA ident) (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound I (qnegative C) (qmul Z A) E D hD inv err)


/-- Solve a signed contour sum for the normalized right edge.
The other summand retains its original sign and is divided by the same
full-turn sample. -/
theorem normalize_contour_resolve_sum (p z right remainder E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (near : Γ ⊢[PRAAx] distanceBounded (qadd right remainder) qzero E D) :
    Γ ⊢[PRAAx] distanceBounded (normalizeContour p z right)
      (qmul (reciprocal (ap2 fullTurnName p z)) remainder) E D := by
  let I := reciprocal (ap2 fullTurnName p z)
  have moveSign (x : PTm n) : Γ ⊢[PRAAx] qmul I (qnegative x) ≐ qmul (qnegative I) x :=
    (qmul_commutative _ _).eqTrans ((negative_product x I).eqSymm.eqTrans
      ((negative_congr (qmul_commutative x I)).eqTrans (negative_product I x)))
  have difference : Γ ⊢[PRAAx]
      normalizeContour p z (qadd right remainder) ≐ qsub (normalizeContour p z right) (qmul I remainder) :=
    (moveSign _).eqTrans ((qmul_add (qnegative I) right remainder).eqTrans
      (qadd_congr (moveSign right).eqSymm (negative_product I remainder).eqSymm))
  have scaled := normalize_contour_distance p z (qadd right remainder) qzero E D hD qzero_canonical
    (distance_congr (.eqRefl _) (qmul_zero_right _).eqSymm (.eqRefl _) (.eqRefl _) near)
  exact bound_congr ((qsub_zero_right _ (qmul_canonical _ _)).eqTrans difference) (.eqRefl _) (.eqRefl _) scaled


private theorem swap_addends (a b c : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd a b) c ≐ qadd (qadd a c) b :=
  (qadd_associative a b c).eqTrans
    ((qadd_congr (.eqRefl _) (qadd_commutative b c)).eqTrans (qadd_associative a c b).eqSymm)

/-- Solve the oriented four-edge residual for its normalized right edge.
The remaining edges keep their signs and the actual residue sum has coefficient −1. -/
theorem normalize_contour_residue_formula (t z bottom top right left R E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] canonical R)
    (near : Γ ⊢[PRAAx] distanceBounded
      (qsub (qsub (qadd (qsub bottom top) right) left) (qmul R (qmul twiceImaginary (piSample (t+num 3)))))
      qzero E D) :
    Γ ⊢[PRAAx] distanceBounded (normalizeContour t z right)
      (qsub (qmul (reciprocal (ap2 fullTurnName t z)) (qsub (qsub bottom top) left)) R) E D := by
  let Z := ap2 fullTurnName t z
  let I := reciprocal Z
  let W := qmul R Z
  let T := qsub bottom top
  let B := qsub T left
  have phase : Γ ⊢[PRAAx] Z ≐ qmul twiceImaginary (piSample (t+num 3)) :=
    (CharacterMachinFullTurnName.name_at t one z (le_refl one)).eqTrans (full_turn_phase_literal t)
  have rearrange : Γ ⊢[PRAAx] qsub (qsub (qadd T right) left) W ≐ qadd right (qsub B W) :=
    (qadd_congr (swap_addends T right (qnegative left)) (.eqRefl _)).eqTrans
      ((swap_addends B right (qnegative W)).eqTrans (qadd_commutative _ _))
  have exactResidual : Γ ⊢[PRAAx]
      qsub (qsub (qadd T right) left) (qmul R (qmul twiceImaginary (piSample (t+num 3)))) ≐
        qadd right (qsub B W) :=
    (qsub_congr (.eqRefl (qsub (qadd T right) left)) (qmul_congr (.eqRefl R) phase.eqSymm)).eqTrans rearrange
  have corrected := normalize_contour_resolve_sum t z right (qsub B W) E D hD
    (distance_congr exactResidual (.eqRefl _) (.eqRefl _) (.eqRefl _) near)
  have inverse : Γ ⊢[PRAAx] qmul I Z ≐ qone :=
    (qmul_commutative I Z).eqTrans (reciprocal_identity_of_lower Z one one (le_refl one) (le_refl one)
      (full_turn_lower t z))
  have scaled : Γ ⊢[PRAAx] qmul I W ≐ R :=
    (qmul_congr (.eqRefl I) (qmul_commutative R Z)).eqTrans (cancel_nested_product I Z R hR inverse)
  have negScaled : Γ ⊢[PRAAx] qmul I (qnegative W) ≐ qnegative R :=
    (qmul_commutative I _).eqTrans ((negative_product W I).eqSymm.eqTrans
      (negative_congr ((qmul_commutative W I).eqTrans scaled)))
  have result : Γ ⊢[PRAAx] qmul I (qsub B W) ≐ qsub (qmul I B) R :=
    (qmul_add I B (qnegative W)).eqTrans (qadd_congr (.eqRefl (qmul I B)) negScaled)
  exact distance_congr (.eqRefl _) result (.eqRefl _) (.eqRefl _) corrected


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronTurnNormalization
