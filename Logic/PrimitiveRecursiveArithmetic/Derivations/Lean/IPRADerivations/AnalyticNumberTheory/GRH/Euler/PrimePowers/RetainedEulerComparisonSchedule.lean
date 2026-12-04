import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerRectangularComparison
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure

/-! A cofinal dyadic choice paying the rectangular truncation and
both of the original finite coefficient errors. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerComparisonSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GeneratedExponentTables (count)
open ChangedLevelPrimeFactor (sampleCost)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedEulerSummedConvolution (cutoffDerivative rowBudget)
open RetainedEulerHyperbolicConvolution (hyperbolic_product_at_derivative)
open RetainedEulerRectangularComparison (originalProduct original_product_at_hyperbola)
open RetainedEulerCutoffClock (cutoffClock cutoff_clock_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The dyadic exponent for the common finite cutoff. -/
def cutoffExponent (s : PTm n) : PTm n := num 4*(s+num 5)

def cutoff (s : PTm n) : PTm n := unit (cutoffExponent s)

def precision (s : PTm n) : PTm n :=
  (succ s+num 3*cutoffExponent s+binaryLength (sampleCost : PTm n))+num 8

private theorem multiply_bounds {a b c d : PTm n}
    (h : Γ ⊢[PRAAx] le a b) (g : Γ ⊢[PRAAx] le c d) : Γ ⊢[PRAAx] le (a*c) (b*d) :=
  le_trans (mul_le_mul_right c h) (mul_le_mul_left b g)

private theorem cutoff_is_square (s : PTm n) :
    Γ ⊢[PRAAx] cutoff s ≐ unit (two*(s+num 5))*unit (two*(s+num 5)) := by
  let t := two*(s+num 5)
  exact (congrAp2 powF (show Γ ⊢[PRAAx] cutoffExponent s ≐ t+t by unfold cutoffExponent t; ipra_ring)
    (.eqRefl two)).eqTrans (pw_add two t t)

private theorem hyperbola_paid (s : PTm n) :
    Γ ⊢[PRAAx] le ((num 867*cutoffExponent s)*unit (succ s)) (num 256*unit (two*(s+num 5))) := by
  let m := s+num 5
  let u := unit m
  let S := unit (succ s)
  have hmu : Γ ⊢[PRAAx] le m u := le_trans (le_succ_self m) (RationalClosure.succ_le_two_pow m)
  have larger : Γ ⊢[PRAAx] le (num 3468) (num 4096) :=
    le_of_eq_add (d := num 628) (by ipra_ring)
  have eqU : Γ ⊢[PRAAx] u ≐ S*num 16 :=
    (congrAp2 powF (show Γ ⊢[PRAAx] m ≐ succ s+num 4 by unfold m; ipra_ring) (.eqRefl two)).eqTrans
      ((pw_add two (succ s) (num 4)).eqTrans (congrMul (.eqRefl S) (pw_numeral 2 4)))
  have eqY : Γ ⊢[PRAAx] unit (two*m) ≐ u*u :=
    (congrAp2 powF (show Γ ⊢[PRAAx] two*m ≐ m+m by ipra_ring) (.eqRefl two)).eqTrans (pw_add two m m)
  have right : Γ ⊢[PRAAx] num 4096*u*S ≐ num 256*unit (two*m) :=
    (show Γ ⊢[PRAAx] num 4096*u*S ≐ num 256*(u*(S*num 16)) by ipra_ring).eqTrans
      ((congrMul (.eqRefl _) (congrMul (.eqRefl _) eqU.eqSymm)).eqTrans (congrMul (.eqRefl _) eqY.eqSymm))
  exact le_congr (by unfold cutoffExponent m S; ipra_ring) right
    (mul_le_mul_right S (multiply_bounds larger hmu))

private theorem convolution_paid (s : PTm n) :
    let X := cutoff s
    let B := cutoffExponent s
    Γ ⊢[PRAAx] le ((X*(succ X*(B*sampleCost)+num 9))*unit (succ s)) (unit (precision s)) := by
  let X := cutoff s
  let B := cutoffExponent s
  let C := binaryLength (sampleCost : PTm n)
  let U := unit C
  let Z := X*(X*X)*U
  let S := unit (succ s)
  have hX : Γ ⊢[PRAAx] le one X := unit_positive B
  have hC : Γ ⊢[PRAAx] le sampleCost U := (binary_length_correct (sampleCost : PTm n)).andE₁
  have hBX : Γ ⊢[PRAAx] le B X := le_trans (le_succ_self B) (RationalClosure.succ_le_two_pow B)
  have hsucc : Γ ⊢[PRAAx] le (succ X) (two*X) :=
    le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add (le_refl X) hX)
  have first : Γ ⊢[PRAAx] le (X*(succ X*(B*sampleCost))) (two*Z) :=
    le_congr (.eqRefl _) (by unfold Z; ipra_ring)
      (mul_le_mul_left X (multiply_bounds hsucc (multiply_bounds hBX hC)))
  have remain : Γ ⊢[PRAAx] le X Z :=
    le_congr (Common.mul_one_right X) (by unfold Z; ipra_ring) (mul_le_mul_left X
      (positive_product (X*X) U (positive_product X X hX hX) (unit_positive C)))
  have added : Γ ⊢[PRAAx] le (X*(succ X*(B*sampleCost)+num 9)) (num 11*Z) :=
    le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add first (mul_le_mul_left (num 9) remain))
  have main : Γ ⊢[PRAAx] le (X*(succ X*(B*sampleCost)+num 9)) (num 256*Z) :=
    le_trans added (mul_le_mul_right Z (le_of_eq_add (d := num 245) (by ipra_ring)))
  have triple : Γ ⊢[PRAAx] unit (num 3*B) ≐ X*(X*X) :=
    (congrAp2 powF (show Γ ⊢[PRAAx] num 3*B ≐ B+(B+B) by ipra_ring) (.eqRefl two)).eqTrans
      ((pw_add two B (B+B)).eqTrans (congrMul (.eqRefl _) (pw_add two B B)))
  have eqP : Γ ⊢[PRAAx] unit (precision s) ≐ num 256*Z*S := by
    have step1 := pw_add (Γ := Γ) two (succ s+num 3*B+C) (num 8)
    have step2 := pw_add (Γ := Γ) two (succ s+num 3*B) C
    have step3 := pw_add (Γ := Γ) two (succ s) (num 3*B)
    have calculated : Γ ⊢[PRAAx] unit (precision s) ≐ ((S*(X*(X*X)))*U)*num 256 :=
      step1.eqTrans (congrMul (step2.eqTrans (congrMul
        (step3.eqTrans (congrMul (.eqRefl S) triple)) (.eqRefl U))) (pw_numeral 2 8))
    exact calculated.eqTrans (by unfold Z; ipra_ring)
  exact le_congr (.eqRefl _) eqP.eqSymm (mul_le_mul_right S main)

/-- A primitive-recursive shared cutoff and clock make the difference
between the original product and derivative observations at most 2^-s. -/
theorem original_product_at_dyadic_schedule (s q ordinal floor tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hD : Γ ⊢[PRAAx] le one den) :
    let X := cutoff s
    let p := precision s
    let c := p+num 552
    let K := cutoffClock X floor p tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (originalProduct q ordinal c p K p tpos tneg den X)
      (cutoffDerivative q ordinal c p K p tpos tneg den X) one (unit s) := by
  let X := cutoff s
  let Y := unit (two*(s+num 5))
  let B := cutoffExponent s
  let p := precision s
  let c := p+num 552
  let K := cutoffClock X floor p tpos tneg den
  let U := unit p
  let S := unit (succ s)
  let A := X*(succ X*(B*sampleCost)+num 9)
  have h552 : Γ ⊢[PRAAx] le (num 552) c := le_add_left (num 552) p
  have hp : Γ ⊢[PRAAx] le (num 7) p :=
    le_trans (le_succ_self (num 7)) (le_add_left _ _)
  have src : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q ordinal c p den :=
    .andI hq (.andI hi (.andI h552 (.andI hp hD)))
  have hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c :=
    add_le_add_left p (le_of_eq_add (d := num 26) (by ipra_ring))
  have hU := unit_positive (Γ := Γ) p
  have hS := unit_positive (Γ := Γ) (succ s)
  have hY := unit_positive (Γ := Γ) (two*(s+num 5))
  have hV := positive_product _ _ (Common.one_le_succ (num 255)) hY
  have first := distance_radius_mono _ _ _ _ one S hV hS
    (le_congr (.eqRefl _) (one_mul _).eqSymm (hyperbola_paid s))
    (original_product_at_hyperbola q ordinal c p K p tpos tneg den X Y B src (le_refl _)
      hY (le_congr (cutoff_is_square s) (.eqRefl _) (le_refl X)))
  have next := distance_radius_mono _ _ _ _ A U (positive_product _ _ hU hU) hU
    (le_of_eq_add (d := zero) (by unfold A U rowBudget; ipra_ring))
    (hyperbolic_product_at_derivative q ordinal c p K p tpos tneg den X B src hc
      (cutoff_clock_valid X floor p tpos tneg den) (le_refl _))
  have second := distance_radius_mono _ _ _ _ one S hU hS
    (le_congr (.eqRefl _) (one_mul _).eqSymm (convolution_paid s)) next
  have last := distance_triangle_same _ _ _ _ _ _ hS first second
  have dbl : Γ ⊢[PRAAx] S ≐ two*unit s := (pw_succ two s).eqTrans (mul_comm _ _)
  exact distance_radius_mono _ _ _ _ one (unit s) hS (unit_positive s)
    (le_congr (by ipra_ring) ((congrMul (.eqRefl _) dbl).eqTrans (one_mul _)).eqSymm (le_refl _)) last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerComparisonSchedule
