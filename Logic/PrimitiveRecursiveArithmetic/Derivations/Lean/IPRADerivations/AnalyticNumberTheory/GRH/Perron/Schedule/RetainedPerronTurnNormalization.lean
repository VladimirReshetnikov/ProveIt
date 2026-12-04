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
open CharacterMachinSampleReal (piNumerator piDenominator pi_sample_positive_readback)
open CharacterPiObservation (piSample)
open ComplexLogarithmRemainder (code normSq normSq_code)
open GaussianInverseBinomialRows (negative_product)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianNamedDifference (negative_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul canonical qmul_canonical ofGaussian_represents)
open GaussianRationalInverseQuadraticAlgebra (cancel_nested_product)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower
  reciprocal_identity_of_lower inverse_bound)
open GaussianRationalMetric (qnegative distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pi_sample_lower (p : PTm n) : Γ ⊢[PRAAx] lower (piSample p) one one := by
  let A := piNumerator p
  let D := piDenominator p
  let C := code (ZT.ofNat A) (ZT.ofNat zero)
  have read := pi_sample_positive_readback (Γ := Γ) p
  have hA : Γ ⊢[PRAAx] le D A :=
    le_trans (le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D Common.one_le_two)) read.andE₂.andE₂
  have norm : Γ ⊢[PRAAx] normSq C ≐ A*A := by
    apply deriveNat
    simp only [C,normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  exact lower_from_representation _ _ _ _ _ read.andE₂.andE₁ (le_refl one) read.andE₁
    (le_congr (by ipra_ring) (norm.eqSymm.eqTrans (by ipra_ring)) (Common.mul_le_mul hA hA))

private theorem twice_imaginary_lower : Γ ⊢[PRAAx] lower (twiceImaginary : PTm n) one one := by
  let C := code (ZT.ofNat zero) (ZT.ofNat (two : PTm n))
  have norm : Γ ⊢[PRAAx] normSq C ≐ num 4 := by
    apply deriveNat
    simp only [C,normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  exact lower_from_representation _ C one one one (le_refl one) (le_refl one)
    (ofGaussian_represents C one (le_refl one))
    (le_congr (by ipra_ring) (norm.eqSymm.eqTrans (by ipra_ring))
      (le_of_eq_add (d := num 3) (by ipra_ring) : Γ ⊢[PRAAx] le one (num 4)))

/-- The actual Machin turn is uniformly away from zero at every clock. -/
theorem full_turn_lower (p z : PTm n) : Γ ⊢[PRAAx] lower (ap2 fullTurnName p z) one one := by
  have read := (CharacterMachinFullTurnName.name_at (Γ := Γ) p one z (le_refl one)).eqTrans (full_turn_phase_literal p)
  exact lower_congr read.eqSymm (one_mul one) (one_mul one)
    (product_lower twiceImaginary (piSample (p+num 3)) one one one one (le_refl one) (le_refl one)
      twice_imaginary_lower (pi_sample_lower (p+num 3)))

/-- Orient and divide a contour value by its literal full-turn sample. -/
def normalizeContour (p z C : PTm n) : PTm n :=
  qmul (reciprocal (ap2 fullTurnName p z)) (qnegative C)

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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronTurnNormalization
