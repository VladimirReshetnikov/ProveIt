import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonFold
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonRowError

/-! The two finite Taylor lengths and the boundary row compare the
literal principal evaluation with the regularized raw prefix at a
shared cutoff and centered query. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorSharedObservation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate qmul qadd)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor strictBinaryLength_positive anchor_positive)
open PrincipalTaylorCoefficientProgram (cutoff)
open PrincipalTaylorCommonHead (finiteHead finite_head_eq)
open PrincipalTaylorCommonClock (retimingCost add_distances)
open PrincipalTaylorCommonFold (evaluate_shared headColumns)
open PrincipalTaylorCommonPoleTable (table atSchedule commonClock scheduled_retimed_error)
open PrincipalTaylorCommonRowError (rawHead raw_head_against_finite boundary_against_finite)
open PrincipalTaylorPoleCorrection (boundaryValue)
open ComplexQuarticVariation (weightedPhase)
open RetainedExponentialFoldComparison (weightRows finiteWeight)
open GeneratedVertexNormSamples (principalValue)
open GaussianRationalFubini (columnSumBody)
open RetainedTaylorFiniteExponential (cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawCorrected (H q K p a b tpos tneg den A z : PTm n) : PTm n :=
  let W := rawHead H q K p a b tpos tneg den
  qadd (qadd (qmul (radiusPoint (monus A one) one) W) (qmul z W))
    (boundaryValue q H (weightedPhase K p a b tpos tneg den H))

def rowCost (H A R E : PTm n) : PTm n := (monus A one+R+one)*(H*E)

/-- Uniform row comparisons for the two adjacent degrees transfer
to the complete finite regularized evaluation at the same query. -/
theorem raw_against_shared_table (H q K p a b tpos tneg den A j d z R E D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hH : Γ ⊢[PRAAx] le one H)
    (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (hfull : Γ ⊢[PRAAx] weightRows H K p a b tpos tneg den A j d z E D)
    (hprev : Γ ⊢[PRAAx] weightRows H K p a b tpos tneg den A j (pred d) z E D) :
    Γ ⊢[PRAAx] distanceBounded (rawCorrected H q K p a b tpos tneg den A z)
      (evaluate (table q H j A d) z) (rowCost H A R E) D := by
  let A₀ := radiusPoint (monus A one) one
  have full := raw_head_against_finite H q K p a b tpos tneg den A j d z E D hq hD hfull
  have prev := raw_head_against_finite H q K p a b tpos tneg den A j (pred d) z E D hq hD hprev
  have bd := boundary_against_finite H q K p a b tpos tneg den A j d z E D
    (Common.one_le_of_pos hq) hD hH hfull
  have corrections := add_distances hD
    (add_distances hD (distance_mul_left_one hD (radius_bounded (monus A one) one (le_refl _)) full)
      (distance_mul_left_one hD hz prev)) bd
  have shorter : Γ ⊢[PRAAx] headColumns q H j A z d ≐ finiteHead q H j A z (pred d) :=
    (GaussianRationalFiniteSum.sum_index_congr (columnSumBody cell) (Common.pos_of_one_le hd) (.eqRefl _)).eqTrans
      (finite_head_eq q H j A z (pred d)).eqSymm
  have reads : Γ ⊢[PRAAx] evaluate (table q H j A d) z ≐
      qadd (qadd (qmul A₀ (finiteHead q H j A z d)) (qmul z (finiteHead q H j A z (pred d))))
        (boundaryValue q H (finiteWeight A j d z H)) :=
    (evaluate_shared q H j A d z hq hH).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl z) shorter)) (.eqRefl _))
  exact distance_congr (.eqRefl _) reads.eqSymm (by unfold rowCost; ipra_ring) (.eqRefl _) corrections

private theorem degree_positive (q J k : PTm n) :
    Γ ⊢[PRAAx] le one (pred (termCountFor q J k)) := by
  let A := anchor J
  let M := termCountFor q J k
  let d := pred M
  let L := k+QuarticTaylorBudgets.strictBinaryLength
    (two*(pw two (num 11)*succ q*pw (succ A) two)*(pw two (num 7)*A))
  have hB : Γ ⊢[PRAAx] le two (pw two (num 7)*A) :=
    le_trans (le_congr (Common.pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two (Common.one_le_succ (num 6))))
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (pw two (num 7)) (anchor_positive J)))
  have hL : Γ ⊢[PRAAx] le one L := le_trans (strictBinaryLength_positive _) (le_add_left _ _)
  have hM : Γ ⊢[PRAAx] le two M := le_trans hB
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (pw two (num 7)*A) hL))
  exact Order.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_one_le (termCountFor_positive q J k)) hM)

/-- With the checked row comparisons at the original scheduled cutoff
and their stated precision payment, the regularized raw observation
compares to the actual original principal schedule off-center. -/
theorem raw_against_schedule (q J k K p a b tpos tneg den z E D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] bounded z (succ (anchor J)) one)
    (hfull : let H := cutoff J (coefficientPrecisionFor q J k)
      let d := pred (termCountFor q J k)
      Γ ⊢[PRAAx] weightRows H K p a b tpos tneg den (anchor J) (commonClock q J k) d z E D)
    (hprev : let H := cutoff J (coefficientPrecisionFor q J k)
      let d := pred (termCountFor q J k)
      Γ ⊢[PRAAx] weightRows H K p a b tpos tneg den (anchor J) (commonClock q J k) (pred d) z E D)
    (hpay : let H := cutoff J (coefficientPrecisionFor q J k)
      Γ ⊢[PRAAx] le (rowCost H (anchor J) (succ (anchor J)) E*unit (succ k)) D) :
    Γ ⊢[PRAAx] distanceBounded
      (rawCorrected (cutoff J (coefficientPrecisionFor q J k)) q K p a b tpos tneg den (anchor J) z)
      (principalValue q J k z) (one+(retimingCost (anchor J)+one)) (unit (succ k)) := by
  let H := cutoff J (coefficientPrecisionFor q J k)
  let d := pred (termCountFor q J k)
  have hH : Γ ⊢[PRAAx] le one H :=
    GaussianRationalHorner.positive_product _ _ (le_trans (anchor_positive J) (le_add_right _ _))
      (unit_positive (succ (coefficientPrecisionFor q J k)))
  have raw := raw_against_shared_table H q K p a b tpos tneg den (anchor J) (commonClock q J k) d z
    (succ (anchor J)) E D (Common.pos_of_one_le hq) hH (degree_positive q J k) hD hz hfull hprev
  have near := distance_radius_mono _ _ _ _ one (unit (succ k)) hD (unit_positive _)
    (le_congr (.eqRefl _) (one_mul D).eqSymm hpay) raw
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive _) near (scheduled_retimed_error q J k z hq hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorSharedObservation
