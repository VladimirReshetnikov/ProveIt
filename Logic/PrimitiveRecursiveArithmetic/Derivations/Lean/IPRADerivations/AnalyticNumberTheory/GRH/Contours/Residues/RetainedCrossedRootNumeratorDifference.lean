import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootRadialDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseQuadraticVariation

/-! The first-power estimate for the numerator of the literal retained kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootNumeratorDifference

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPowerDifference (product_difference bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qsub_congr)
open ComplexPhaseQuadraticVariation (stepBudget stepDenominator sample_base_interval_linear)
open RetainedCrossedRootRadialDifference (radialSample power_sample_radial radial_sample_bound radial_sample_distance)
open RetainedHorizontalContourKernel (powerSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original numerator has first-order coefficients `120/64` in the
radial component and `81/64` in the absolute ordinate. Both finite
rounding costs are retained on its actual external clock. -/
theorem numerator_difference_bound (p x d a b y h L B : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hy : Γ ⊢[PRAAx] le one y) (hL : Γ ⊢[PRAAx] le one L)
    (short : Γ ⊢[PRAAx] le (num 8*h) y) (hx : Γ ⊢[PRAAx] le (num 16*x) (num 9*d))
    (ht : Γ ⊢[PRAAx] le x (two*d))
    (cut : Γ ⊢[PRAAx] le ((num 16*L)*x) ((num 8*L+one)*d))
    (hdyadic : Γ ⊢[PRAAx] le y (unit L)) (hsquare : Γ ⊢[PRAAx] le y (B*B))
    (hph : Γ ⊢[PRAAx] le (num 8*ad a b) (d*y)) :
    let U := unit p
    let Y := y+h
    let K := num 120*d+num 81*ad a b
    let E := num 128*pw Y (num 3)*(U+two)+num 144*B*h*y*U
    Γ ⊢[PRAAx] bounded (qsub (powerSample p Y x d a b) (powerSample p y x d a b))
      (B*h*K*(U+two)*U+d*E) (num 64*d*(U*U)) := by
  intro U Y K E
  let c := monus (two*d) x
  let r := radialSample p c d Y
  let s := radialSample p c d y
  let F := ComplexPhase.sample p Y b a d
  let G := ComplexPhase.sample p y b a d
  let v := ad a b
  let A := num 15*B*h*U+num 16*pw Y (num 3)
  let D := num 64*d*(U*U)
  let P := stepDenominator p y d
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := Common.one_le_succ (num 7)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 63)) hd)
    (positive_product _ _ hU hU)
  have hP : Γ ⊢[PRAAx] le one P := positive_product _ _ (positive_product _ _ h8 (positive_product _ _ hd hy)) hU
  have phaseGuard : Γ ⊢[PRAAx] le (num 8*Foundations.GapDecision.zabs (⟨b,a⟩ : ZT n)) (d*y) := by
    change Γ ⊢[PRAAx] le (num 8*ad b a) (d*y)
    exact le_congr (congrMul (.eqRefl _) (add_comm _ _)) (.eqRefl _) hph
  have phase := sample_base_interval_linear p y h b a d hy hd phaseGuard
  have phaseMagnitude := ComplexPhaseMagnitude.sample_bound (Γ := Γ) p Y b a d (.andI (le_trans hy (le_add_right y h)) hd)
  have weight := radial_sample_bound p x d y L B hd hy hL ht cut hdyadic hsquare
  have drift := radial_sample_distance p x d y h L B hd hy hL short hx ht cut hdyadic hsquare
  have left : Γ ⊢[PRAAx] bounded (GaussianRationalHorner.qmul (qsub r s) F) (num 8*d*A*(U+two)) D := by
    have old := positive_product _ _ (positive_product _ _ h8 hU) hU
    have bound := bounded_product (qsub r s) F A (num 8*U) (U+two) U (positive_product _ _ h8 hU) hU drift phaseMagnitude
    exact bounded_radius_mono _ _ _ _ _ old hD (le_of_eq_add (d := zero) (by dsimp only [D]; ipra_ring)) bound
  have right : Γ ⊢[PRAAx] bounded (GaussianRationalHorner.qmul s (qsub F G))
      (num 81*B*h*v*(U+two)*U+num 144*d*B*h*y*U) D := by
    have old := positive_product (num 8) P h8 hP
    have bound := bounded_product s (qsub F G) (num 9*y*B) (num 8) (h*stepBudget p y b a d) P h8 hP weight phase
    have showPay : Γ ⊢[PRAAx] le ((num 9*y*B*(h*stepBudget p y b a d))*D)
        ((num 81*B*h*v*(U+two)*U+num 144*d*B*h*y*U)*(num 8*P)) := by
      let slack := (num 81*B*h*v*two*U)*(num 8*P)
      refine le_of_eq_add (d := slack) ?_
      change Γ ⊢[PRAAx] _ ≐ (num 9*y*B*(h*(num 9*ad b a*U+num 16*(d*y))))*D+slack
      refine (by dsimp only [slack,D,P,stepDenominator]; ipra_ring : Γ ⊢[PRAAx] _ ≐
        (num 9*y*B*(h*(num 9*v*U+num 16*(d*y))))*D+slack).eqTrans ?_
      exact congrAdd (congrMul (congrMul (.eqRefl _) (congrMul (.eqRefl _)
        (congrAdd (congrMul (congrMul (.eqRefl _) (add_comm _ _)) (.eqRefl _)) (.eqRefl _)))) (.eqRefl _)) (.eqRefl _)
    exact bounded_radius_mono _ _ _ _ _ old hD showPay bound
  have read := (qsub_congr (Γ := Γ) (power_sample_radial p Y x d a b) (power_sample_radial p y x d a b)).eqTrans
    (product_difference r s F G)
  exact bound_congr read.eqSymm (by dsimp only [K,E,A,v]; ipra_ring) (.eqRefl _)
    (bounded_sum_same _ _ _ _ D hD left right)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootNumeratorDifference
