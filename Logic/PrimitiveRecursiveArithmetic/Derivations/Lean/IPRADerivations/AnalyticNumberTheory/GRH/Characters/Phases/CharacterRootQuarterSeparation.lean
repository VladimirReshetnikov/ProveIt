import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootQuarterFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootQuarterProduct

/-!
# Quantitative separation of the literal root sampler on a half-turn

The actual quarter-phase has magnitude at most (15/16) and a lower
magnitude controlled by its positive real Machin observation. The finite
fourth-power comparison transports the resulting apartness to the actual
root sample at its original precision.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootQuarterSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open CharacterPiObservation (piSample)
open CharacterRootObservation (phaseInput rootSample rootSample_canonical)
open CharacterRootPhaseArithmetic (quarterPhase_bounded)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootQuarterProduct (fourthPower fourthPowerBudget quarter_root_distance)
open CharacterRootQuarterPhaseBound (imaginaryArgument imaginary_norm)
open CharacterRootQuarterFactors (separationFactor fourth_chord fourth_power_eq)
open GaussianArctangentCayleyValues (imaginaryCode)
open GaussianRationalHorner (qmul qmul_canonical positive_product canonical_unique
  ofGaussian_canonical ofGaussian_represents qmul_represents represents represents_congr)
open GaussianRationalMetric (bounded_to_cleared qsub squaredTolerance squared_tolerance_represents
  comparison_of_cleared distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalSyntheticDivision (qone qsub_congr)
open GaussianRationalReciprocal (bound_congr power)
open GaussianRationalDistanceOrder (distance_radius_mono)
open ComplexLogarithmRemainder (code scale eval_re_code eval_im_code)
open GaussianRootAlgebra (re_mul im_mul re_scale im_scale equal_of_values)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def quarterHeight (r a : PTm n) : PTm n := (two*r)*a
private def quarterDen (h b : PTm n) : PTm n := (num 4*h)*b

def halfTurnDenominator (h : PTm n) : PTm n := two*(separationFactor*h)

/-- Binary precision that pays the exact fourth-power transport budget. -/
def halfTurnPrecision (h : PTm n) : PTm n :=
  GaussianRootSchedule.binaryLength (fourthPowerBudget*halfTurnDenominator h)

theorem half_turn_budget {h t : PTm n} (ht : Γ ⊢[PRAAx] le (halfTurnPrecision h) t) :
    Γ ⊢[PRAAx] le (fourthPowerBudget*halfTurnDenominator h) (pw two t) :=
  le_trans (GaussianRootSchedule.binary_length_correct _).andE₁
    (pw_le_pw_exp (le_succ_self one) ht)

private theorem quarter_phase_read (p h r a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hb : Γ ⊢[PRAAx] le one b)
    (hpi : Γ ⊢[PRAAx] represents (piSample (p+num 3)) (code (ZT.ofNat a) (ZT.ofNat zero)) b) :
    Γ ⊢[PRAAx] phaseInput p (num 4*h) r ≐ imaginaryArgument (quarterHeight r a) (quarterDen h b) := by
  let E := num 4*h
  let u := code (ZT.ofNat zero) (ZT.ofNat (two*r))
  let v := code (ZT.ofNat a) (ZT.ofNat zero)
  let s := scale (quarterHeight r a) imaginaryCode
  have h4 : Γ ⊢[PRAAx] le one (num 4) := le_of_eq_add (d := num 3) (by ipra_ring)
  have hE := positive_product _ _ h4 hh
  have hD := positive_product E b hE hb
  have rep := qmul_represents (GaussianRationalHorner.ofGaussian u E) (piSample (p+num 3)) u v E b
    hE hb (ofGaussian_represents _ _ hE) hpi
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.mul u v) s := by
    apply equal_of_values <;>
      simp only [u,v,s,re_mul,im_mul,re_scale,im_scale,imaginaryCode,quarterHeight,
        eval_re_code,eval_im_code,ZT.toZ_ofNat] <;> ipra_simps <;> ring
  exact canonical_unique _ _ _ _ (qmul_canonical _ _) (ofGaussian_canonical _ _ hD) hD
    (represents_congr (.eqRefl _) e (.eqRefl _) rep) (ofGaussian_represents _ _ hD)

private theorem lower_mono {z A B C D : PTm n}
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (C*B) (A*D)) (hl : Γ ⊢[PRAAx] lower z A B) :
    Γ ⊢[PRAAx] lower z C D := by
  have cmp : Γ ⊢[PRAAx] RationalArgmin.rationalLE (squaredTolerance C D) (squaredTolerance A B) :=
    comparison_of_cleared _ _ _ _ _ _ (positive_product D D hD hD) (positive_product B B hB hB)
      (squared_tolerance_represents C D hD) (squared_tolerance_represents A B hB)
      (le_congr (by ipra_ring) (by ipra_ring) (le_mul_mono h h))
  exact RationalArgmin.transitive cmp hl

set_option maxHeartbeats 500000 in
/-- The literal root has a uniform margin on the positive half-turn once its
Machin observation supplies the real representation with value at least two. -/
theorem half_turn_apart_of_pi_readback (p h r t a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le one r)
    (hhalf : Γ ⊢[PRAAx] le (two*r) h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a)
    (hpi : Γ ⊢[PRAAx] represents (piSample (p+num 3)) (code (ZT.ofNat a) (ZT.ofNat zero)) b)
    (hbudget : Γ ⊢[PRAAx] le (fourthPowerBudget*halfTurnDenominator h) (pw two t)) :
    Γ ⊢[PRAAx] lower (qsub (rootSample p h r) qone) one (halfTurnDenominator h) := by
  let E := num 4*h
  let A := quarterHeight r a
  let B := quarterDen h b
  let S := scale A imaginaryCode
  let W := rootSample p E r
  let L := separationFactor*h
  let H := halfTurnDenominator h
  let F := fourthPower W
  let Z := rootSample p h r
  have h4 : Γ ⊢[PRAAx] le one (num 4) := le_of_eq_add (d := num 3) (by ipra_ring)
  have h16 : Γ ⊢[PRAAx] le one (num 16) := le_of_eq_add (d := num 15) (by ipra_ring)
  have hs := positive_product _ _ (positive_product _ _ h16 h16) (positive_product _ _ h16 h16)
  have hB := positive_product E b (positive_product _ _ h4 hh) hb
  have hL := positive_product separationFactor h hs hh
  have hH := positive_product two L (le_succ_self one) hL
  have he := quarter_phase_read p h r a b hh hb hpi
  have hard := GaussianRationalReciprocal.bound_congr he (.eqRefl _) (.eqRefl _)
    (quarterPhase_bounded p h r hh hhalf)
  have cleared := bounded_to_cleared _ S B (num 15) (num 16) hB h16 (ofGaussian_represents _ _ hB) hard
  have hcap : Γ ⊢[PRAAx] le (num 16*A) (num 15*B) :=
    Common.le_of_sq_le (le_congr
      ((congrMul (.eqRefl _) (imaginary_norm (Γ := Γ) A)).eqTrans (by ipra_ring))
      (by ipra_ring) cleared)
  have hK : Γ ⊢[PRAAx] le one (num 21+p) :=
    le_of_eq_add (d := num 20+p) (by ipra_ring)
  have merge : Γ ⊢[PRAAx] W ≐ scalarSum (imaginaryArgument A B) (num 21+p) := by
    unfold W rootSample
    ipra_congr (scalarSum (var 0) (var 1) : PTm 2)
      with [he, .eqRefl _] using [GaussianRationalPolynomialExponential.subst_scalarSum]
  have fourth : Γ ⊢[PRAAx] power (scalarSum (imaginaryArgument A B) (num 21+p)) (num 4) ≐ F :=
    (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) merge.eqSymm).eqTrans
      (fourth_power_eq _ (rootSample_canonical p E r))
  have hlo : Γ ⊢[PRAAx] lower (qsub F qone) A (separationFactor*B) := lower_congr (qsub_congr fourth (.eqRefl qone)) (.eqRefl _) (.eqRefl _)
    (fourth_chord A B (num 21+p) hB hK hcap)
  have hA : Γ ⊢[PRAAx] le (num 4*b) A :=
    le_congr (by ipra_ring) (.eqRefl _) (le_mul_mono (mul_le_mul_left two hr) ha)
  have hrad : Γ ⊢[PRAAx] le (one*(separationFactor*B)) (A*L) :=
    le_congr (by unfold B quarterDen; ipra_ring) (.eqRefl _)
      (mul_le_mul_right (separationFactor*h) hA)
  have ref := lower_mono (positive_product _ _ hs hB) hL hrad hlo
  have hrh : Γ ⊢[PRAAx] le r h :=
    le_trans (le_of_eq_add (d := r) (by ipra_ring)) hhalf
  have d := distance_radius_mono F Z fourthPowerBudget (pw two t) one H
    (GaussianCoefficientNameBounds.unit_positive t) hH
    (le_congr (.eqRefl _) (by ipra_ring) hbudget) (quarter_root_distance p h r t hh hrh hp)
  have derr : Γ ⊢[PRAAx] distanceBounded (qsub F qone) (qsub Z qone) (one*one) (succ one*L) :=
    bound_congr (GaussianNameArithmetic.sum_difference_cancel_right F Z
      (GaussianRationalMetric.qnegative qone)).eqSymm (by ipra_ring) (.eqRefl _) d
  exact GaussianRationalWeightedApartness.lower_after_relative_error _ _ one L one hL (le_refl one) ref derr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootQuarterSeparation
