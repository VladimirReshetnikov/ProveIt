import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftPowerAmplitude
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootRadialDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseQuadraticVariation

/-! The low-bin estimate for the literal left contour kernel numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftLowBinNumerator

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPowerDifference (product_difference bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qsub_congr)
open ComplexPhaseQuadraticVariation (stepBudget stepDenominator sample_base_interval_linear)
open RetainedCrossedRootAmplitude (amplitude amplitude_le_later_add_rounding)
open RetainedCrossedRootRadialDifference
  (radialSample power_sample_radial radial_bound_from_amplitude radial_distance_from_amplitude)
open RetainedKernelDividedDifference (numerator)
open RetainedLeftPowerAmplitude (left_radial_amplitude_secant scaled_weight_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At the original left real part, the upward and downward drift of the
rounded radial amplitude fit the same cleared 8/5 secant budget. -/
private theorem radial_change (p y h L S C D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S)
    (hL : Γ ⊢[PRAAx] le (num 8*L) (num 3*S)) (small : Γ ⊢[PRAAx] le (num 8*h) y)
    (early : Γ ⊢[PRAAx] le (D*amplitude p (monus (two*S) L) S y) (y*C*unit p)) :
    let c := monus (two*S) L
    Γ ⊢[PRAAx] le (num 5*D*ad (amplitude p c S (y+h)) (amplitude p c S y))
      (num 8*h*C*unit p+num 10*D*pw (y+h) (num 3)) := by
  intro c
  let Y := y+h
  let A := amplitude p c S Y
  let B := amplitude p c S y
  let W := num 5*y
  let Z := W+num 8*h
  let T := num 8*h*C*unit p+num 10*D*pw Y (num 3)
  have cy : Γ ⊢[PRAAx] le y Y := le_add_right _ _
  have hZ : Γ ⊢[PRAAx] le Z (num 6*y) :=
    le_congr (.eqRefl _) (by dsimp only [W]; ipra_ring) (add_le_add_left W small)
  refine .orE (le_total B A) ?_ ?_
  · let Δ := le B A :: Γ
    let e := monus A B
    have hBA : Δ ⊢[PRAAx] le B A := Prf.hyp0
    have abs : Δ ⊢[PRAAx] ad A B ≐ e := (congrAdd (.eqRefl _) hBA).eqTrans (add_zero _)
    have atA : Δ ⊢[PRAAx] A ≐ B+e := eq_add_of_le hBA
    have secant : Δ ⊢[PRAAx] le (W*A) (Z*(B+pw y (num 3))) :=
      left_radial_amplitude_secant p y h L S hy.wk hS.wk hL.wk small.wk
    have diff : Δ ⊢[PRAAx] le (W*e) (num 8*h*B+Z*pw y (num 3)) := by
      refine le_of_add_le_add_right (c := W*B) (le_congr ?_ ?_ secant)
      · exact (congrMul (.eqRefl W) atA).eqTrans (by ipra_ring)
      · dsimp only [Z]; ipra_ring
    have main : Δ ⊢[PRAAx] le (D*(num 8*h*B)) (y*(num 8*h*C*unit p)) :=
      le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 8*h) early.wk)
    have rounding : Δ ⊢[PRAAx] le (D*(Z*pw y (num 3))) (y*(num 10*D*pw Y (num 3))) := by
      have hz : Δ ⊢[PRAAx] le Z (num 10*y) :=
        le_trans hZ.wk (le_of_eq_add (d := num 4*y) (by ipra_ring))
      exact le_congr (.eqRefl _) (by ipra_ring)
        (mul_le_mul_left D (Common.mul_le_mul hz (pw_le_pw (num 3) cy.wk)))
    have scaled : Δ ⊢[PRAAx] le (y*(num 5*D*e)) (y*T) :=
      le_congr (by dsimp only [W]; ipra_ring) (by dsimp only [T]; ipra_ring)
        (le_trans (mul_le_mul_left D diff)
          (le_congr (by ipra_ring) (.eqRefl _) (add_le_add₂ main rounding)))
    exact le_congr (congrMul (.eqRefl _) abs.eqSymm) (.eqRefl _) (Common.mul_cancel_le hy.wk scaled)
  · let Δ := le A B :: Γ
    let e := monus B A
    have hAB : Δ ⊢[PRAAx] le A B := Prf.hyp0
    have abs : Δ ⊢[PRAAx] ad A B ≐ e := (congrAdd hAB (.eqRefl _)).eqTrans (zero_add _)
    have hc : Γ ⊢[PRAAx] le c (num 3*S) :=
      le_trans (Common.monus_le_self _ _) (le_of_eq_add (d := S) (by ipra_ring))
    have decrease : Δ ⊢[PRAAx] le B (A+pw Y (num 3)) :=
      amplitude_le_later_add_rounding p c S y Y hS.wk hy.wk cy.wk hc.wk
    have eBound : Δ ⊢[PRAAx] le e (pw Y (num 3)) := le_of_add_le_add_right (c := A)
      (le_congr ((eq_add_of_le hAB).eqTrans (add_comm _ _)) (add_comm _ _) decrease)
    have room : Δ ⊢[PRAAx] le (num 5*D*pw Y (num 3)) T :=
      le_of_eq_add (d := num 8*h*C*unit p+num 5*D*pw Y (num 3)) (by dsimp only [T]; ipra_ring)
    exact le_congr (congrMul (.eqRefl _) abs.eqSymm) (.eqRefl _)
      (le_trans (mul_le_mul_left (num 5*D) eBound) room)

/-- The two dyadic payment inequalities suffice to absorb literal finite
rounding while retaining the original low-bin numerator budget. -/
theorem numerator_linear_bound (p y h L S a b C D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hL : Γ ⊢[PRAAx] le (num 8*L) (num 3*S)) (small : Γ ⊢[PRAAx] le (num 8*h) y)
    (height : Γ ⊢[PRAAx] le (num 8*ad a b) (S*y))
    (scale : Γ ⊢[PRAAx] le (pw y (num 3)*pw D (num 8)) (pw C (num 8)))
    (clock : Γ ⊢[PRAAx] le (num 64*y) (unit p))
    (radialRounding : Γ ⊢[PRAAx] le (num 64*D*pw (y+h) (num 3)) (h*C*unit p)) :
    Γ ⊢[PRAAx] bounded (numerator p y h L S a b)
      (h*C*(num 72*S+num 45*ad a b)) (num 40*S*D) := by
  let c := monus (two*S) L
  let Y := y+h
  let U := unit p
  let v := ad a b
  let A := radialSample p c S Y
  let B := radialSample p c S y
  let F := ComplexPhase.sample p Y b a S
  let G := ComplexPhase.sample p y b a S
  let E := num 40*S*D
  let P := stepDenominator p y S
  have hU := unit_positive (Γ := Γ) p
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 39)) hS) hD
  have hP : Γ ⊢[PRAAx] le one P :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7))
      (positive_product _ _ hS hy)) hU
  have phaseGuard : Γ ⊢[PRAAx] le
      (num 8*Foundations.GapDecision.zabs (⟨b,a⟩ : ZT n)) (S*y) := by
    change Γ ⊢[PRAAx] le (num 8*ad b a) (S*y)
    exact le_congr (congrMul (.eqRefl _) (add_comm _ _)) (.eqRefl _) height
  have phase := sample_base_interval_linear p y h b a S hy hS phaseGuard
  have early : Γ ⊢[PRAAx] le (D*amplitude p c S y) (y*C*U) := by
    have expand : Γ ⊢[PRAAx] D*amplitude p c S y ≐ (D*pw y two*rootWeight p c S y)*y :=
      (congrMul (.eqRefl _) (congrMul (pw_succ y two) (.eqRefl _))).eqTrans (by ipra_ring)
    exact le_congr expand.eqSymm (by ipra_ring)
      (mul_le_mul_right y (scaled_weight_bound p y L S C D hy hS hL scale))
  have weight := radial_bound_from_amplitude p c S y (y*C) D hD early
  let δ := ad (amplitude p c S Y) (amplitude p c S y)
  have changeBound : Γ ⊢[PRAAx] le (num 5*D*δ) (num 8*h*C*U+num 10*D*pw Y (num 3)) :=
    radial_change p y h L S C D hy hS hL small early
  have changePay : Γ ⊢[PRAAx] le (num 3*D*δ) (num 5*h*C*U) := by
    have paid : Γ ⊢[PRAAx] le (num 30*D*pw Y (num 3)) (h*C*U) :=
      le_trans (le_of_eq_add (d := num 34*D*pw Y (num 3)) (by ipra_ring)) radialRounding
    have next : Γ ⊢[PRAAx] le (num 3*(num 8*h*C*U+num 10*D*pw Y (num 3)))
        (num 5*(num 5*h*C*U)) :=
      le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (num 24*h*C*U) paid)
    have paidScaled : Γ ⊢[PRAAx] le (num 5*(num 3*D*δ)) (num 5*(num 5*h*C*U)) :=
      le_congr (by ipra_ring) (.eqRefl _) (le_trans (mul_le_mul_left (num 3) changeBound) next)
    exact Common.mul_cancel_le (Common.one_le_succ (num 4)) paidScaled
  have h3D := positive_product (Γ := Γ) (num 3) D (Common.one_le_succ (num 2)) hD
  have drift := radial_distance_from_amplitude p c S Y y (num 5*h*C) (num 3*D) h3D changePay
  have h64 : Γ ⊢[PRAAx] le (num 64) U :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 64) hy)) clock
  have h32 : Γ ⊢[PRAAx] le one (num 32) := Common.one_le_succ (num 31)
  have magnitude : Γ ⊢[PRAAx] bounded F (num 33) (num 32) :=
    bounded_radius_mono _ _ _ _ _ hU h32
      (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (num 32*U) h64))
      (ComplexPhaseMagnitude.sample_bound p Y b a S (.andI (le_trans hy (le_add_right _ _)) hS))
  have left : Γ ⊢[PRAAx] bounded (qmul (qsub A B) F) (num 70*S*h*C) E := by
    have raw := bounded_product _ _ _ _ _ _ h3D h32 drift magnitude
    have paid : Γ ⊢[PRAAx] le (((num 5*h*C)*num 33)*E)
        ((num 70*S*h*C)*((num 3*D)*num 32)) :=
      le_of_eq_add (d := num 120*S*h*C*D) (by dsimp only [E]; ipra_ring)
    exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ h3D h32) hE paid raw
  have right : Γ ⊢[PRAAx] bounded (qmul B (qsub F G)) (h*C*(two*S+num 45*v)) E := by
    have raw := bounded_product _ _ _ _ _ _ hD hP weight phase
    have swap : Γ ⊢[PRAAx] stepBudget p y b a S ≐ num 9*v*U+num 16*(S*y) :=
      congrAdd (congrMul (congrMul (.eqRefl _) (add_comm _ _)) (.eqRefl _)) (.eqRefl _)
    have residual : Γ ⊢[PRAAx] le (num 640*y) (num 16*U) := by
      have h40 : Γ ⊢[PRAAx] le (num 40*y) U :=
        le_trans (le_of_eq_add (d := num 24*y) (by ipra_ring)) clock
      exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 16) h40)
    let M := h*C*D*S*S*y
    let N := num 360*h*C*D*S*y*v*U
    have pay : Γ ⊢[PRAAx] le ((y*C*(h*stepBudget p y b a S))*E)
        ((h*C*(two*S+num 45*v))*(D*P)) := by
      refine le_congr ?_ ?_ (add_le_add_left N (mul_le_mul_left M residual))
      · exact (by dsimp only [N,M,E]; ipra_ring : Γ ⊢[PRAAx] N+M*(num 640*y) ≐
          (y*C*(h*(num 9*v*U+num 16*(S*y))))*E).eqTrans
            (congrMul (congrMul (.eqRefl _) (congrMul (.eqRefl _) swap.eqSymm)) (.eqRefl _))
      · dsimp only [N,M,P,stepDenominator]; ipra_ring
    exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD hP) hE pay raw
  have read : Γ ⊢[PRAAx] numerator p y h L S a b ≐ _ :=
    (qsub_congr (power_sample_radial p Y L S a b) (power_sample_radial p y L S a b)).eqTrans
      (product_difference A B F G)
  exact bound_congr read.eqSymm (by dsimp only [v]; ipra_ring) (.eqRefl _)
    (bounded_sum_same _ _ _ _ E hE left right)

/-- A dyadic enclosure of the later endpoint gives a finite cofinal
precision for the rounded low-bin estimate. -/
theorem clock_of_dyadic_endpoint (p Y T : PTm n)
    (endpoint : Γ ⊢[PRAAx] le Y (unit (two*T)))
    (clock : Γ ⊢[PRAAx] le (num 6+num 6*T) p) :
    Γ ⊢[PRAAx] le (num 64*pw Y (num 3)) (unit p) := by
  have exponents : Γ ⊢[PRAAx] (two*T)*num 3 ≐ num 6*T := by ipra_ring
  have cube : Γ ⊢[PRAAx] pw (unit (two*T)) (num 3) ≐ unit (num 6*T) :=
    (pw_pow two (two*T) (num 3)).eqTrans (congrAp2 powF exponents (.eqRefl _))
  have paid : Γ ⊢[PRAAx] num 64*pw (unit (two*T)) (num 3) ≐ unit (num 6+num 6*T) :=
    (congrMul (pw_numeral 2 6).eqSymm cube).eqTrans (pw_add _ _ _).eqSymm
  exact le_trans (le_congr (.eqRefl _) paid (mul_le_mul_left (num 64) (pw_le_pw (num 3) endpoint)))
    (pw_le_pw_exp (Common.one_le_succ one) clock)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftLowBinNumerator
