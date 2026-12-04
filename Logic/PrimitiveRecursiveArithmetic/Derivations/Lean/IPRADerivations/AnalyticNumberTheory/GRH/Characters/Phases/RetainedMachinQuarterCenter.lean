import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinFullTurnPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinSampleReal

/-! # Quantitative centering of the actual Machin quarter-turn name -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMachinQuarterCenter

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterPiObservation (piSample)
open CharacterPiRadius (piSample_eq_machin)
open CharacterMachinSampleReal (center pi_sample_near_center)
open CharacterMachinPhaseAlgebra (halfImaginary quarter_machin full_turn_name_at)
open CharacterMachinFullTurnName (fullTurnName)
open CharacterMachinFullTurnPeriod (full_turn_phase_cross)
open CharacterMachinCayleyPeriod (quarterF quarterArgument quadratureFullTurnF turnArgument)
open CharacterMachinExponential (fourF fourData four_input)
open CharacterMachinNameAssembly (four_error)
open GaussianArctangentCayleyValues (imaginaryCode imaginaryPoint)
open GaussianArctangentPartialQuadrature (nameF data)
open GaussianArctangentPartialExponential (exponential_input)
open GaussianExponentialRadiusIndependence (input_widen)
open GaussianExponentialReference (add_input)
open GaussianExponentialInverse (negative_input)
open GaussianRadiusExponentialName (input)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (add_at)
open GaussianNameRingLaws (negativeF negativeData)
open GaussianNameEquivalence (cross_diagonal_at)
open ComplexLogarithmRemainder (code scale oneCode normSq normSq_code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_mul im_mul re_one im_one re_sub im_sub re_scale im_scale)
open GaussianRationalHorner (ofGaussian ofGaussian_represents ofGaussian_canonical
  qmul qmul_canonical qmul_represents canonical canonical_congr canonical_unique represents_congr positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_represents bounded_of_same_denominator)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono distance_symmetric)
open GaussianRationalSyntheticDivision (qmul_congr qone_canonical)
open GaussianRationalReciprocal (qone qone_represents_scaled bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianCoefficientNameBounds (unit unit_positive)
open StandardGaussianFiniteFolds (naturalPoint)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "R" => ((two+two)+(two+two))
local notation "Q" => (R+R)

theorem machin_quarter_input :
    Γ ⊢[PRAAx] input quarterF Q (quarterArgument : PTm n) := by
  let b := data one (num 239 : PTm n)
  have h₁ : Γ ⊢[PRAAx] le one (num 239 : PTm n) := by ipra_le 238
  have h₂ : Γ ⊢[PRAAx] le two R := by ipra_le 6
  have h₃ : Γ ⊢[PRAAx] le one (num 5 : PTm n) := by ipra_le 4
  have hb := input_widen nameF two R b (exponential_input one (num 239) h₁ h₁) h₂
  exact add_input fourF (negativeF nameF) R (fourData (num 5)) (negativeData b)
    (four_input (num 5) h₃) (negative_input nameF R b hb)

def literalQuarter (p : PTm n) : PTm n := qmul halfImaginary (piSample (p+num 3))

private theorem literal_quarter_read (p z : PTm n) :
    Γ ⊢[PRAAx] ap2 fullTurnName p z ≐ qmul (naturalPoint (num 4)) (literalQuarter p) := by
  let A := CharacterPiObservation.arctanSample (num 5 : PTm n) ((p+num 3)+num 5)
  let B := CharacterPiObservation.arctanSample (num 239 : PTm n) ((p+num 3)+num 5)
  have m := (qmul_congr (.eqRefl halfImaginary) (piSample_eq_machin (Γ := Γ) (p+num 3))).eqTrans
    (quarter_machin A B)
  exact (full_turn_name_at p z).eqTrans (qmul_congr (.eqRefl _) m.eqSymm)

private def quarterScale : PTm n := ofGaussian oneCode (num 4)

private theorem fraction_radius (z D : PTm n) (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] normSq z ≐ one) :
    Γ ⊢[PRAAx] bounded (ofGaussian z D) one D :=
  bounded_of_same_denominator hD (ofGaussian_represents z D hD)
    (le_congr h.eqSymm (one_mul one).eqSymm (le_refl one))

private theorem quarter_scale_unit :
    Γ ⊢[PRAAx] qmul (quarterScale : PTm n) (naturalPoint (num 4)) ≐ qone := by
  let D : PTm n := num 4
  let A := code (ZT.ofNat D) (ZT.ofNat zero)
  have hD : Γ ⊢[PRAAx] le one D := by unfold D; ipra_le 3
  have p := qmul_represents (quarterScale : PTm n) (naturalPoint D) oneCode A D one hD (le_refl one)
    (ofGaussian_represents _ _ hD) (ofGaussian_represents _ _ (le_refl one))
  have e : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul oneCode A) (scale D oneCode) := by
    apply equal_of_values <;>
      simp only [re_mul,im_mul,re_one,im_one,re_scale,im_scale,A,eval_re_code,eval_im_code,ZT.toZ_ofNat] <;>
      (ipra_simps; ring)
  exact canonical_unique _ _ _ D (qmul_canonical _ _) qone_canonical hD
    (represents_congr (.eqRefl _) e (Common.mul_one_right D) p) (qone_represents_scaled D)

private theorem quarter_scale_back (w : PTm n) (hw : Γ ⊢[PRAAx] canonical w) :
    Γ ⊢[PRAAx] qmul quarterScale (qmul (naturalPoint (num 4)) w) ≐ w :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr quarter_scale_unit (.eqRefl w)).eqTrans
      ((qmul_commutative qone w).eqTrans (qmul_one_right w hw)))

/-- A full-turn sample comparison gives a finite quarter-turn comparison
at the same dyadic precision, without a separate quadrature schedule. -/
theorem quarter_sample_error (p z : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (ap2 quarterF p quarterArgument) (literalQuarter p)
      (num 11) (num 4*unit p) := by
  let a := fourData (num 5 : PTm n)
  let b := data one (num 239 : PTm n)
  let q := ap2 quarterF p (quarterArgument : PTm n)
  have qc : Γ ⊢[PRAAx] canonical q :=
    canonical_congr (add_at fourF (negativeF nameF) a (negativeData b) p)
      (GaussianFastValueCut.recode_canonical _)
  have r := four_error quarterF (quarterArgument : PTm n) p machin_quarter_input.andE₁ qc
  have t := cross_diagonal_at p (full_turn_phase_cross (Γ := Γ) z)
  have s := distance_symmetric _ _ _ _ (unit_positive p) r
  have err := distance_triangle_same _ _ _ _ _ _ (unit_positive p) s
    (distance_symmetric _ _ _ _ (unit_positive p) t)
  have h₄ : Γ ⊢[PRAAx] le one (num 4 : PTm n) := by ipra_le 3
  have cap : Γ ⊢[PRAAx] bounded (quarterScale : PTm n) one (num 4) :=
    fraction_radius oneCode (num 4) h₄ ComplexLogarithmRemainder.normSq_one
  have scaled := distance_mul_left h₄ (unit_positive p) cap err
  have q' := quarter_scale_back q qc
  have w' := (qmul_congr (Γ := Γ) (.eqRefl quarterScale) (literal_quarter_read p z)).eqTrans
    (quarter_scale_back (literalQuarter p) (qmul_canonical _ _))
  exact distance_congr q' w' (by ipra_ring) (.eqRefl _) scaled

private theorem half_imaginary_bound : Γ ⊢[PRAAx] bounded (halfImaginary : PTm n) one two := by
  apply fraction_radius imaginaryCode two Common.one_le_two
  apply deriveNat
  rw [imaginaryCode,normSq_code,ZT.toZ_ofNat,ZT.toZ_ofNat]
  ipra_simps; ring

private theorem scaled_center :
    Γ ⊢[PRAAx] qmul (halfImaginary : PTm n) center ≐
      ofGaussian (code (ZT.ofNat zero) (ZT.ofNat (num 8))) (num 5) := by
  let A := imaginaryCode (n := n)
  let B := code (ZT.ofNat (num 16 : PTm n)) (ZT.ofNat zero)
  let C := code (ZT.ofNat zero) (ZT.ofNat (num 8 : PTm n))
  let D : PTm n := num 5
  have hD : Γ ⊢[PRAAx] le one D := by unfold D; ipra_le 4
  have hE := positive_product _ _ Common.one_le_two hD
  have p := qmul_represents (halfImaginary : PTm n) center A B two D Common.one_le_two hD
    (ofGaussian_represents A two Common.one_le_two) (ofGaussian_represents B D hD)
  have eq : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul A B) (scale two C) := by
    apply equal_of_values <;> simp only [re_mul,im_mul,re_scale,im_scale] <;>
      simp only [A,B,C,imaginaryCode,eval_re_code,eval_im_code,ZT.toZ_ofNat] <;> (ipra_simps; ring)
  have rep := GaussianRationalSyntheticDivision.rescale_to (ofGaussian C D) C D two (two*D)
    (ofGaussian_represents C D hD) (mul_comm _ _)
  exact canonical_unique _ _ _ (two*D) (qmul_canonical _ _) (ofGaussian_canonical _ _ hD) hE
    (represents_congr (.eqRefl _) eq (.eqRefl _) p) rep

private theorem scale_center_gap :
    Γ ⊢[PRAAx] distanceBounded (qmul (halfImaginary : PTm n) center) imaginaryPoint (num 3) (num 5) := by
  let A := code (ZT.ofNat zero) (ZT.ofNat (num 8 : PTm n))
  let B := scale (num 5) (imaginaryCode (n := n))
  let C := code (ZT.ofNat zero) (ZT.ofNat (num 3 : PTm n))
  let D : PTm n := num 5
  have hD : Γ ⊢[PRAAx] le one D := by unfold D; ipra_le 4
  have hi := GaussianRationalSyntheticDivision.rescale_to (Γ := Γ) (imaginaryPoint : PTm n) imaginaryCode one D D
    (ofGaussian_represents _ _ (le_refl _)) (one_mul _)
  have p := qsub_represents (ofGaussian A D) imaginaryPoint A B D hD (ofGaussian_represents _ _ hD) hi
  have e : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub A B) C := by
    apply equal_of_values <;> simp only [re_sub,im_sub,B,re_scale,im_scale] <;>
      simp only [A,C,imaginaryCode,eval_re_code,eval_im_code,ZT.toZ_ofNat] <;> (ipra_simps; ring)
  have norm : Γ ⊢[PRAAx] normSq C ≐ num 3*num 3 := by
    dsimp only [C]
    apply deriveNat
    rw [normSq_code,ZT.toZ_ofNat,ZT.toZ_ofNat]
    ipra_simps; ring
  exact distance_congr scaled_center.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (bounded_of_same_denominator hD (represents_congr (.eqRefl _) e (.eqRefl _) p)
      (le_congr norm.eqSymm (.eqRefl _) (le_refl _)))

theorem literal_quarter_center (p : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (literalQuarter p) (imaginaryPoint : PTm n) one one := by
  have h₂ : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_two
  have h₄ : Γ ⊢[PRAAx] le one (two*two : PTm n) := LeanProofs.IPRA.Analysis.GaussianRationalHorner.positive_product _ _ h₂ h₂
  have h₅ : Γ ⊢[PRAAx] le one (num 5 : PTm n) := by ipra_le 4
  have close := distance_mul_left h₂ h₂ half_imaginary_bound (pi_sample_near_center (Γ := Γ) (p+num 3))
  have e := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ h₄ h₅ close scale_center_gap
  exact distance_radius_mono _ _ _ _ _ _ (LeanProofs.IPRA.Analysis.GaussianRationalHorner.positive_product _ _ h₄ h₅)
    (le_refl one) (by ipra_le 3) e

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMachinQuarterCenter
