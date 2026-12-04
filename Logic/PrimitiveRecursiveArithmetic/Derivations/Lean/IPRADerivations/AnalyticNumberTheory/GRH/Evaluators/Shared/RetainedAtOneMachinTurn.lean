import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedMachinQuarterCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedArctangentAtOneCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorSquareObservation
import IPRADerivations.Analysis.Exponential.Names.LocalEstimates.GaussianNamedExponentialQuarterUniqueness

/-! # Identification of the native at-one quadrature with the literal Machin phase -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAtOneMachinTurn

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterMachinFullTurnName (fullTurnName)
open CharacterMachinFullTurnPeriod (full_turn_phase_cross)
open CharacterMachinCayleyPeriod (quarterF quarterArgument quarter_exponential_cross quadratureFullTurnF turnArgument)
open CharacterMachinNameAssembly (doubleNameF doubleData)
open RetainedMachinQuarterCenter (literalQuarter literal_quarter_center quarter_sample_error machin_quarter_input)
open RetainedArctangentAtOneCenter (sample_near_center)
open RetainedInteriorSquareObservation (atOneFourF atOneFourData square_against_machin_of_cross)
open RetainedInteriorSquareReduction (centralSquare)
open RetainedInteriorRootSquare (strictInterior)
open GaussianArctangentPartialQuadrature (nameF data sample sample_at name_regular)
open GaussianArctangentPartialExponential (exponential_input exponential_cross)
open GaussianArctangentCayleyValues (value imaginaryPoint right_endpoint)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialConstantPowers (constant_cross_congr)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedExponentialQuarterUniqueness (lateRadius injective)
open GaussianRadiusExponentialName (input)
open GaussianNameArithmetic (add_equivalent add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_to_diagonal)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_scale
  distance_radius_mono)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalReciprocal (bound_congr)
open GaussianExponentialReference (unit_monotone)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "R" => ((two+two)+(two+two))
local notation "Q" => (R+R)

private theorem late_difference_sample (p : PTm n) (hp : Γ ⊢[PRAAx] le (num 4) p) :
    Γ ⊢[PRAAx] bounded
      (ap2 (GaussianNamedDifference.nameF nameF quarterF) p
        (GaussianNamedDifference.data (data one one) quarterArgument)) (num 3) one := by
  let a := data (one : PTm n) one
  let b : PTm n := quarterArgument
  let u := ap2 nameF p a
  let v := ap2 quarterF p b
  let T := unit p
  let D := num 4*T
  have hT := unit_positive (Γ := Γ) p
  have h₄ : Γ ⊢[PRAAx] le one (num 4 : PTm n) := by ipra_le 3
  have hD := positive_product _ _ h₄ hT
  have ha := name_regular (Γ := Γ) (one : PTm n) one (le_refl _) (le_refl _)
  have hb := (machin_quarter_input (Γ := Γ)).andE₁
  have e₁ := distance_congr (sample_at (Γ := Γ) p one one).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (sample_near_center p)
  have e₂ := distance_symmetric _ _ _ _ (le_refl one) (literal_quarter_center (Γ := Γ) p)
  have e := distance_radius_scale (le_refl one) hD (distance_triangle_same _ _ _ _ _ _ (le_refl one) e₁ e₂)
  have close : Γ ⊢[PRAAx] distanceBounded u (literalQuarter p) (num 8*T) D :=
    distance_congr (.eqRefl _) (.eqRefl _) (by unfold T; ipra_ring) (one_mul _) e
  have g := distance_triangle_same _ _ _ _ _ _ hD close
    (distance_symmetric _ _ _ _ hD (quarter_sample_error (Γ := Γ) p zero))
  have raw := (GaussianReconstructionRoots.distance_zero_iff (qsub u v) _ D hD).iffMpr g
  have retime := distance_radius_scale hT h₄ (GaussianNamedDifference.sample_error nameF quarterF a b p ha hb)
  have later : Γ ⊢[PRAAx] distanceBounded
      (ap2 (GaussianNamedDifference.nameF nameF quarterF) p (GaussianNamedDifference.data a b))
      (qsub u v) (num 24) D :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (mul_comm _ _) retime
  have tiny := distance_triangle_same _ _ _ _ _ _ hD later raw
  have eq : Γ ⊢[PRAAx] unit (num 4) ≐ num 16 :=
    LeanProofs.IPRA.DiophantineNumberTheory.AperyMultibound.pw_num 2 4
  have size : Γ ⊢[PRAAx] le (num 35) (num 4*T) :=
    le_trans (by ipra_le 29 : Γ ⊢[PRAAx] le (num 35) (num 64))
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) (le_congr eq (.eqRefl _) (unit_monotone hp))))
  have pay : Γ ⊢[PRAAx] le (num 24+(num 8*T+num 11)) (num 3*D) :=
    le_congr (by ipra_ring) (by unfold D; ipra_ring) (add_le_add_left (num 8*T) size)
  exact (GaussianReconstructionRoots.distance_zero_iff _ (num 3) one (le_refl one)).iffMp
    (GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ hD (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) pay) tiny)

ipra_subst quarterArgument [CharacterMachinExponential.fourData,CharacterMachinExponential.twiceData]

theorem late_at_one_difference :
    Γ ⊢[PRAAx] lateRadius (GaussianNamedDifference.nameF nameF quarterF)
      (GaussianNamedDifference.data (data one one) quarterArgument) (num 4) := by
  refine .allI (.impI ?_)
  let p : PTm (n+1) := var 0
  let Δ := le (Syn.shift (num 4 : PTm n)) p :: Γ.map Fm.shift
  have hp : Δ ⊢[PRAAx] le (num 4) p := by
    simpa only [Δ,Syn.shift,LeanProofs.IPRA.PTm.subst_num] using
      (Prf.hyp0 : Δ ⊢[PRAAx] le (Syn.shift (num 4 : PTm n)) p)
  simpa only [Δ,p,Syn.shift,GaussianNamedDifference.subst_data,GaussianArctangentPartialQuadrature.subst_data,
    subst_quarterArgument,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,LeanProofs.IPRA.PTm.subst_num]
    using late_difference_sample p hp

theorem at_one_quarter_cross :
    Γ ⊢[PRAAx] crossEquivalent nameF quarterF (data one one) (quarterArgument : PTm n) := by
  let A := data (one : PTm n) one
  let B : PTm n := quarterArgument
  let E := GaussianRadiusExponentialName.nameF
  let D := GaussianRadiusExponentialName.data (n := n)
  have ha := exponential_input (Γ := Γ) (one : PTm n) one (le_refl _) (le_refl _)
  have native : Γ ⊢[PRAAx] crossEquivalent (E nameF) constantF (D two A) (imaginaryPoint : PTm n) :=
    cross_trans _ _ _ _ _ _ (exponential_cross one one (le_refl _) (le_refl _))
      (constant_cross_congr _ _ (right_endpoint one (le_refl _)))
  have same : Γ ⊢[PRAAx] crossEquivalent (E nameF) (E quarterF) (D two A) (D Q B) :=
    cross_trans _ _ _ _ _ _ native (cross_symm _ _ _ _ quarter_exponential_cross)
  exact injective nameF quarterF two Q A B (num 4) ha machin_quarter_input late_at_one_difference same

/-- Four copies of the native at-one quadrature agree with the actual
literal Machin full-turn phase at all precisions. -/
theorem at_one_full_turn_cross (z : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent atOneFourF fullTurnName atOneFourData z := by
  let A := data (one : PTm n) one
  let B : PTm n := quarterArgument
  have a := name_regular (Γ := Γ) (one : PTm n) one (le_refl _) (le_refl _)
  have b := (machin_quarter_input (Γ := Γ)).andE₁
  have cross := cross_to_diagonal _ _ _ _ (at_one_quarter_cross (Γ := Γ))
  have twice := add_equivalent nameF quarterF nameF quarterF A B A B a b a b cross cross
  have diag := cross_to_diagonal _ _ _ _ twice
  have aa := add_fast nameF nameF A A a a
  have bb := add_fast quarterF quarterF B B b b
  have four : Γ ⊢[PRAAx] crossEquivalent atOneFourF quadratureFullTurnF atOneFourData turnArgument :=
    add_equivalent (doubleNameF nameF) (doubleNameF quarterF) (doubleNameF nameF) (doubleNameF quarterF)
      (doubleData A) (doubleData B) (doubleData A) (doubleData B) aa bb aa bb diag diag
  exact cross_trans _ _ _ _ _ _ four (cross_symm _ _ _ _ (full_turn_phase_cross z))

/-- The weighted literal central square agrees quantitatively with the
original Machin full turn, with independent mesh and phase allowances. -/
theorem square_against_machin (J S L U r K c B D p z : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D) :
    Γ ⊢[PRAAx] distanceBounded (centralSquare J S U r K c)
      (GaussianRationalHorner.qmul c (ap2 fullTurnName p z))
      (B*(num 18*unit p+num 15*K)) (D*(K*unit p)) :=
  square_against_machin_of_cross J S L U r K c B D p z hS hK hi hD hc (at_one_full_turn_cross z)

/-- A shared tolerance can be paid using the actual mesh and dyadic
clocks. Replacing V by the root count times a requested denominator
gives the corresponding per-occurrence bound for a sum. -/
theorem square_against_machin_paid (J S L U r K c B D p z V : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D)
    (hV : Γ ⊢[PRAAx] le one V) (hm : Γ ⊢[PRAAx] le (num 36*B*V) K)
    (hp : Γ ⊢[PRAAx] le (num 30*B*V) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (centralSquare J S U r K c)
      (GaussianRationalHorner.qmul c (ap2 fullTurnName p z)) one V := by
  let T := unit p
  let A := B*(num 18*T+num 15*K)*V
  have hT := unit_positive (Γ := Γ) p
  have hKT := positive_product _ _ hK hT
  have d := positive_product _ _ hD hKT
  have twice : Γ ⊢[PRAAx] le (two*A) (two*(K*T)) :=
    le_congr (by unfold A; ipra_ring) (by ipra_ring)
      (add_le_add₂ (mul_le_mul_right T hm) (mul_le_mul_right K hp))
  have pay := le_trans (LeanProofs.IPRA.mul_le_cancel (d' := one) twice)
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (K*T) hD))
  exact distance_radius_mono _ _ _ _ _ _ d hV
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay)
    (square_against_machin J S L U r K c B D p z hS hK hi hD hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAtOneMachinTurn
