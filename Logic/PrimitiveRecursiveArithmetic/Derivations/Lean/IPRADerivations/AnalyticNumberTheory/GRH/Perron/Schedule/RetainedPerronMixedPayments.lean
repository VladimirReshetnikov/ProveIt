import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronMixedRowError
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedRightPerronSmoothedAverage
import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianExponentialReference

/-! Separate the payments for the summed Perron side, winding and phase errors. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMixedPayments

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticDyadicTail (dyadic)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RetainedPrimePowerEulerName (clock shell fixed_sampling_square_clock_paid)
open RetainedPerronMixedRowError (phaseErrorDenominator phaseErrorNumerator phase_error_denominator_positive)
open GeneratedExponentTables (count)
open GaussianRationalDistanceOrder (distance_congr)
open RetainedRightContourEulerRows (signedEulerWindow)
open RetainedRightPerronSeparation (euler_window_prime_power_fold)
open RetainedRightPerronSmoothedAverage
  (cutoffMixedRowErrors sampledAverage scalar_mixed_rows_from_cutoffs prime_power_perron_average_mixed_paid)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientCap (s : PTm n) : PTm n := num 65*binaryLength (dyadic (shell s))

def uniformMultiplier (s v : PTm n) : PTm n :=
  coefficientCap s*pred (dyadic (shell s))*unit (succ v)

def heightScale (b v : PTm n) : PTm n := num 16*b*unit (succ v)+two

def closingHeight (b s v : PTm n) : PTm n := heightScale b v*coefficientCap s

def windingBudget (b X T p : PTm n) : PTm n :=
  num 22*unit p+num 32*b*(X+num 11)*T

def phaseBudget (b M s p : PTm n) : PTm n :=
  (two*M)*b*(num 12*unit p+num 352*unit (clock s))

def refinedBudgetNumerator (b X M T s p h : PTm n) : PTm n :=
  windingBudget b X T p*phaseErrorDenominator s p h+phaseBudget b M s p*(h*(T*unit p))

def refinedBudgetDenominator (s p h T : PTm n) : PTm n :=
  (h*(T*unit p))*phaseErrorDenominator s p h

/-- Each of the four uniform contributions is paid separately. The
side and phase contributions can use different height bounds. -/
theorem mixed_aggregate_payments_at_height (s p b h M Mh T v : PTm n)
    (hh : Γ ⊢[PRAAx] le one h)
    (side : Γ ⊢[PRAAx] le (coefficientCap s*(num 16*b)*unit (succ v)) M)
    (winding_height : Γ ⊢[PRAAx] le (num 22*uniformMultiplier s v) T)
    (winding_phase : Γ ⊢[PRAAx] le (num 32*uniformMultiplier s v*b*(dyadic (shell s)+num 11)) (unit p))
    (sample : Γ ⊢[PRAAx] le (num 24*uniformMultiplier s v*Mh*b) (unit (clock s)))
    (phase : Γ ⊢[PRAAx] le (num 704*uniformMultiplier s v*Mh*b) (unit p)) :
    let X := dyadic (shell s)
    let E := refinedBudgetNumerator b X Mh T s p h
    let F := refinedBudgetDenominator s p h T
    Γ ⊢[PRAAx] le (coefficientCap s*(num 16*b)*unit (succ v)) (num 64*(h*M)) ⋏
      le (coefficientCap s*E*pred X*unit (succ v)) (num 64*F) := by
  let X := dyadic (shell s)
  let C := uniformMultiplier s v
  let P := unit p
  let J := unit (clock s)
  let Q := num 6*h
  let L := phaseErrorDenominator s p h
  let W := h*(T*P)
  have weak (k a : PTm n) (hk : Γ ⊢[PRAAx] le one k) : Γ ⊢[PRAAx] le a (k*a) :=
    le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a hk)
  have hQ : Γ ⊢[PRAAx] le one Q := positive_product _ _ (Common.one_le_succ (num 5)) hh
  have w₁ : Γ ⊢[PRAAx] le (C*(num 22*P)*L) (W*L) :=
    le_congr (by ipra_ring) (by dsimp only [W]; ipra_ring)
      (mul_le_mul_right (P*L) (le_trans winding_height (weak h T hh)))
  have w₂ : Γ ⊢[PRAAx] le (C*(num 32*b*(X+num 11)*T)*L) (W*L) :=
    le_congr (by ipra_ring) (by dsimp only [W]; ipra_ring)
      (mul_le_mul_right (T*L) (le_trans winding_phase (weak h P hh)))
  have r₁ : Γ ⊢[PRAAx] le (C*((two*Mh)*b*(num 12*P))*W) (W*L) :=
    le_congr (by ipra_ring) (by dsimp only [L,phaseErrorDenominator,Q,P,J]; ipra_ring)
      (mul_le_mul_right (P*W) (le_trans sample (weak Q J hQ)))
  have r₂ : Γ ⊢[PRAAx] le (C*((two*Mh)*b*(num 352*J))*W) (W*L) :=
    le_congr (by ipra_ring) (by dsimp only [L,phaseErrorDenominator,Q,P,J]; ipra_ring)
      (mul_le_mul_right (J*W) (le_trans phase (weak Q P hQ)))
  have hside : Γ ⊢[PRAAx] le (coefficientCap s*(num 16*b)*unit (succ v)) (num 64*(h*M)) :=
    le_trans side (le_congr (.eqRefl _) (by ipra_ring)
      (weak (num 64*h) M (positive_product _ _ (Common.one_le_succ (num 63)) hh)))
  have sum := Common.add_le_add (Common.add_le_add w₁ w₂) (Common.add_le_add r₁ r₂)
  have small : Γ ⊢[PRAAx] le
      (coefficientCap s*refinedBudgetNumerator b X Mh T s p h*pred X*unit (succ v))
      (num 4*(W*L)) :=
    le_congr (by dsimp only [C,uniformMultiplier,refinedBudgetNumerator,windingBudget,phaseBudget,X,P,J,W]; ipra_ring)
      (by ipra_ring) sum
  exact .andI hside (le_trans small
    (le_congr (.eqRefl _) (.eqRefl (num 64*refinedBudgetDenominator s p h T))
      (mul_le_mul_right (W*L) (le_of_eq_add (d := num 60) (by ipra_ring)))))

/-- Each of the four uniform contributions is paid separately. The
inverse-square side contribution only uses the selected height. -/
theorem mixed_aggregate_payments (s p b h M T v : PTm n)
    (hh : Γ ⊢[PRAAx] le one h)
    (side : Γ ⊢[PRAAx] le (coefficientCap s*(num 16*b)*unit (succ v)) M)
    (winding_height : Γ ⊢[PRAAx] le (num 22*uniformMultiplier s v) T)
    (winding_phase : Γ ⊢[PRAAx] le (num 32*uniformMultiplier s v*b*(dyadic (shell s)+num 11)) (unit p))
    (sample : Γ ⊢[PRAAx] le (num 24*uniformMultiplier s v*M*b) (unit (clock s)))
    (phase : Γ ⊢[PRAAx] le (num 704*uniformMultiplier s v*M*b) (unit p)) :
    let X := dyadic (shell s)
    let E := refinedBudgetNumerator b X M T s p h
    let F := refinedBudgetDenominator s p h T
    Γ ⊢[PRAAx] le (coefficientCap s*(num 16*b)*unit (succ v)) (num 64*(h*M)) ⋏
      le (coefficientCap s*E*pred X*unit (succ v)) (num 64*F) :=
  mixed_aggregate_payments_at_height s p b h M M T v hh side winding_height winding_phase sample phase

/-- This height pays the side term using the actual coefficient cutoff. -/
theorem closingHeight_pays (b s v : PTm n) :
    Γ ⊢[PRAAx] le (coefficientCap s*(num 16*b)*unit (succ v)) (closingHeight b s v) :=
  le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (coefficientCap s)
    (le_add_right (num 16*b*unit (succ v)) two))

/-- The fixed phase cost after paying the outer height is quadratic
in the coefficient bound. Its remaining factor is independent of s. -/
def roundingCost (b v : PTm n) : PTm n := num 24*heightScale b v*b

private theorem original_rounding_at_height_pays (b s v Mh : PTm n)
    (hMh : Γ ⊢[PRAAx] le Mh (two*closingHeight b s v))
    (hs : Γ ⊢[PRAAx] le (v+binaryLength (roundingCost b v)) s) :
    Γ ⊢[PRAAx] le (num 24*uniformMultiplier s v*Mh*b) (unit (clock s)) := by
  let X := dyadic (shell s)
  let L := coefficientCap s
  let E := roundingCost b v
  have xeq : Γ ⊢[PRAAx] X ≐ succ (pred X) :=
    Common.pos_of_one_le (unit_positive (two*shell s))
  have predX : Γ ⊢[PRAAx] le (pred X) X :=
    le_congr (.eqRefl _) xeq.eqSymm (le_succ_self _)
  have time : Γ ⊢[PRAAx] two*unit (succ v) ≐ unit (v+two) :=
    (mul_comm _ _).eqTrans ((pw_succ two (succ v)).eqSymm.eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl two)))
  have before := mul_le_mul_left (num 24*L*unit (succ v)*b) (Common.mul_le_mul hMh predX)
  have after : Γ ⊢[PRAAx] (num 24*L*unit (succ v)*b)*((two*closingHeight b s v)*X) ≐
      E*L*L*X*unit (v+two) :=
    (by dsimp only [E,roundingCost,closingHeight]; ipra_ring :
      Γ ⊢[PRAAx] (num 24*L*unit (succ v)*b)*((two*closingHeight b s v)*X) ≐
        E*L*L*X*(two*unit (succ v))).eqTrans (congrMul (.eqRefl _) time)
  exact le_trans (le_congr (by dsimp only [L,X,uniformMultiplier]; ipra_ring) after before)
    (fixed_sampling_square_clock_paid E v s hs)

theorem original_rounding_pays (b s v : PTm n)
    (hs : Γ ⊢[PRAAx] le (v+binaryLength (roundingCost b v)) s) :
    Γ ⊢[PRAAx] le (num 24*uniformMultiplier s v*closingHeight b s v*b) (unit (clock s)) :=
  original_rounding_at_height_pays b s v (closingHeight b s v)
    (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (closingHeight b s v) (closingHeight b s v))) hs

/-- One later winding index pays the height-independent winding term. -/
def closingWindingIndex (s v : PTm n) : PTm n := succ (num 22*uniformMultiplier s v)

theorem closingWindingIndex_pays (s v : PTm n) :
    Γ ⊢[PRAAx] le (num 22*uniformMultiplier s v) (closingWindingIndex s v) :=
  le_succ_self _

/-- The remaining winding and late phase costs only need a lower bound
on the freely adjustable common numerator precision. -/
def precisionCost (s b M v : PTm n) : PTm n :=
  num 32*uniformMultiplier s v*b*(dyadic (shell s)+num 11)+num 704*uniformMultiplier s v*M*b

theorem common_precision_pays (s b M v p : PTm n)
    (hp : Γ ⊢[PRAAx] le (binaryLength (precisionCost s b M v)) p) :
    Γ ⊢[PRAAx] le (num 32*uniformMultiplier s v*b*(dyadic (shell s)+num 11)) (unit p) ⋏
      le (num 704*uniformMultiplier s v*M*b) (unit p) := by
  have total := le_trans (binary_length_correct (precisionCost s b M v)).andE₁ (unit_monotone hp)
  exact .andI (le_trans (le_add_right _ _) total) (le_trans (le_add_left _ _) total)

/-- A cofinal starting observation covers the smoothing interval and
pays the rounding budget at every later original Euler sample. -/
def observationFloor (b y h v : PTm n) : PTm n :=
  v+binaryLength (roundingCost b v)+binaryLength (y+h)

theorem observation_covers_cutoff (b y h v s : PTm n)
    (hs : Γ ⊢[PRAAx] le (observationFloor b y h v) s) :
    Γ ⊢[PRAAx] le (y+h) (dyadic (shell s)) := by
  have index := le_trans (le_add_left (binaryLength (y+h)) (v+binaryLength (roundingCost b v))) hs
  have shellIndex : Γ ⊢[PRAAx] le s (two*shell s) :=
    le_of_eq_add (d := s+num 10) (by unfold shell; ipra_ring)
  exact le_trans (binary_length_correct (y+h)).andE₁ (unit_monotone (le_trans index shellIndex))

private theorem scheduled_tolerance_at_height_paid (s p b y h v Mh : PTm n)
    (hMh : Γ ⊢[PRAAx] le Mh (two*closingHeight b s v))
    (hh : Γ ⊢[PRAAx] le one h)
    (hs : Γ ⊢[PRAAx] le (observationFloor b y h v) s)
    (hp : Γ ⊢[PRAAx] le (binaryLength (precisionCost s b Mh v)) p) :
    let X := dyadic (shell s)
    let M := closingHeight b s v
    let T := closingWindingIndex s v
    Γ ⊢[PRAAx] le (coefficientCap s*(num 16*b)*unit (succ v)) (num 64*(h*M)) ⋏
      le (coefficientCap s*refinedBudgetNumerator b X Mh T s p h*pred X*unit (succ v))
        (num 64*refinedBudgetDenominator s p h T) := by
  have late := le_trans (le_add_right (v+binaryLength (roundingCost b v)) (binaryLength (y+h))) hs
  have precise := common_precision_pays s b Mh v p hp
  exact mixed_aggregate_payments_at_height s p b h (closingHeight b s v) Mh (closingWindingIndex s v) v hh
    (closingHeight_pays b s v) (closingWindingIndex_pays s v) precise.andE₁
    (original_rounding_at_height_pays b s v Mh hMh late) precise.andE₂

theorem scheduled_tolerance_paid (s p b y h v : PTm n)
    (hh : Γ ⊢[PRAAx] le one h)
    (hs : Γ ⊢[PRAAx] le (observationFloor b y h v) s)
    (hp : Γ ⊢[PRAAx] le (binaryLength (precisionCost s b (closingHeight b s v) v)) p) :
    let X := dyadic (shell s)
    let M := closingHeight b s v
    let T := closingWindingIndex s v
    Γ ⊢[PRAAx] le (coefficientCap s*(num 16*b)*unit (succ v)) (num 64*(h*M)) ⋏
      le (coefficientCap s*refinedBudgetNumerator b X M T s p h*pred X*unit (succ v))
        (num 64*refinedBudgetDenominator s p h T) :=
  scheduled_tolerance_at_height_paid s p b y h v (closingHeight b s v)
    (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (closingHeight b s v) (closingHeight b s v))) hh hs hp

/-- The marked rational height may reach M+1. The original sampling
clock still pays the later phase using its two-bit reserve. -/
theorem scheduled_tolerance_at_marked_height_paid (s p b y h v : PTm n)
    (hM : Γ ⊢[PRAAx] le one (closingHeight b s v))
    (hh : Γ ⊢[PRAAx] le one h)
    (hs : Γ ⊢[PRAAx] le (observationFloor b y h v) s)
    (hp : Γ ⊢[PRAAx] le (binaryLength (precisionCost s b (succ (closingHeight b s v)) v)) p) :
    let X := dyadic (shell s)
    let M := closingHeight b s v
    let T := closingWindingIndex s v
    Γ ⊢[PRAAx] le (coefficientCap s*(num 16*b)*unit (succ v)) (num 64*(h*M)) ⋏
      le (coefficientCap s*refinedBudgetNumerator b X (succ M) T s p h*pred X*unit (succ v))
        (num 64*refinedBudgetDenominator s p h T) := by
  let M := closingHeight b s v
  have hMh : Γ ⊢[PRAAx] le (succ M) (two*M) :=
    le_congr (succ_eq_add_one M).eqSymm (by ipra_ring) (add_le_add_left M hM)
  exact scheduled_tolerance_at_height_paid s p b y h v (succ M) hMh hh hs hp

/-- The two numerators in the pointwise original cutoff comparison. -/
def cutoffSideBudget (B : PTm n) : PTm n := num 8*(two*pw B (num 3))

def cutoffUniformBudget (B X M T s p h : PTm n) : PTm n :=
  (num 11*unit p+(num 8*((num 4*pw B (num 3))*(X+num 11)))*T)*phaseErrorDenominator s p h+
    phaseErrorNumerator s p B M*(h*(T*unit p))

/-- Apply the paid bounds to the two actual cutoff comparisons
with a common phase height cap, retaining the separate side height. -/
theorem two_cutoff_average_at_height_paid (k s y h q o S H U Z p M Mh T v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] le one h) (hM : Γ ⊢[PRAAx] le one M) (hT : Γ ⊢[PRAAx] le one T)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hX : Γ ⊢[PRAAx] le (y+h) (dyadic (shell s)))
    (pays : let X := dyadic (shell s)
      let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le (coefficientCap s*(num 16*b)*unit (succ v)) (num 64*(h*M)) ⋏
        le (coefficientCap s*refinedBudgetNumerator b X Mh T s p h*pred X*unit (succ v))
          (num 64*refinedBudgetDenominator s p h T))
    (upper : let X := dyadic (shell s)
      Γ ⊢[PRAAx] cutoffMixedRowErrors k s (y+h) h S H U Z (cutoffSideBudget (y+h)) (h*M)
        (cutoffUniformBudget (y+h) X Mh T s p h) (refinedBudgetDenominator s p h T))
    (lower : let X := dyadic (shell s)
      Γ ⊢[PRAAx] cutoffMixedRowErrors k s y h S H U Z (cutoffSideBudget y) (h*M)
        (cutoffUniformBudget y X Mh T s p h) (refinedBudgetDenominator s p h T)) :
    Γ ⊢[PRAAx] distanceBounded (signedEulerWindow k s y h q o S H U)
      (qmul (qnegative Z) (sampledAverage s y h q o)) one (unit v) := by
  let X := dyadic (shell s)
  let A₁ := cutoffSideBudget (y+h)
  let A₂ := cutoffSideBudget y
  let E₁ := cutoffUniformBudget (y+h) X Mh T s p h
  let E₂ := cutoffUniformBudget y X Mh T s p h
  let D := h*M
  let F := refinedBudgetDenominator s p h T
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hh hM
  have hF : Γ ⊢[PRAAx] le one F := positive_product _ _
    (positive_product _ _ hh (positive_product _ _ hT (unit_positive p)))
    (phase_error_denominator_positive s p h hh)
  have square : Γ ⊢[PRAAx] le (coefficientCap s*(A₁+A₂)*unit (succ v)) (num 64*D) :=
    le_congr (by dsimp only [A₁,A₂,cutoffSideBudget]; ipra_ring) (.eqRefl _) pays.andE₁
  have fixed : Γ ⊢[PRAAx] le (coefficientCap s*(E₁+E₂)*pred X*unit (succ v)) (num 64*F) :=
    le_congr (by dsimp only [E₁,E₂,cutoffUniformBudget,refinedBudgetNumerator,
      windingBudget,phaseBudget,phaseErrorNumerator,X]; ipra_ring) (.eqRefl _) pays.andE₂
  exact distance_congr (euler_window_prime_power_fold k s y h q o S H U hU).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (prime_power_perron_average_mixed_paid k s y h q o S H U Z (A₁+A₂) D (E₁+E₂) F v
      hq ho hh hD hF hX square fixed
      (scalar_mixed_rows_from_cutoffs k s y h S H U Z A₁ A₂ D E₁ E₂ F hU hh hD hF upper lower))

/-- Apply the paid bounds to the two actual cutoff comparisons
to obtain the requested tolerance for the finite Euler average. -/
theorem two_cutoff_average_paid (k s y h q o S H U Z p M T v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] le one h) (hM : Γ ⊢[PRAAx] le one M) (hT : Γ ⊢[PRAAx] le one T)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hX : Γ ⊢[PRAAx] le (y+h) (dyadic (shell s)))
    (pays : let X := dyadic (shell s)
      let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le (coefficientCap s*(num 16*b)*unit (succ v)) (num 64*(h*M)) ⋏
        le (coefficientCap s*refinedBudgetNumerator b X M T s p h*pred X*unit (succ v))
          (num 64*refinedBudgetDenominator s p h T))
    (upper : let X := dyadic (shell s)
      Γ ⊢[PRAAx] cutoffMixedRowErrors k s (y+h) h S H U Z (cutoffSideBudget (y+h)) (h*M)
        (cutoffUniformBudget (y+h) X M T s p h) (refinedBudgetDenominator s p h T))
    (lower : let X := dyadic (shell s)
      Γ ⊢[PRAAx] cutoffMixedRowErrors k s y h S H U Z (cutoffSideBudget y) (h*M)
        (cutoffUniformBudget y X M T s p h) (refinedBudgetDenominator s p h T)) :
    Γ ⊢[PRAAx] distanceBounded (signedEulerWindow k s y h q o S H U)
      (qmul (qnegative Z) (sampledAverage s y h q o)) one (unit v) :=
  two_cutoff_average_at_height_paid k s y h q o S H U Z p M M T v
    hq ho hh hM hT hU hX pays upper lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMixedPayments
