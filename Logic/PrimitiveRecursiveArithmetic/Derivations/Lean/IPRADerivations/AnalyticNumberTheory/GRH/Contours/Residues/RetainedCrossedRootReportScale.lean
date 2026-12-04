import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalCrossedRootPayoff

/-! Object arithmetic for the original report width and the two dyadic endpoint bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootReportScale

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianRationalMetric (bounded)
open RetainedCrossedRootBin (realCut)
open RetainedCrossedRootWeightCap (weightedScale weightedScaleAt commonRounding commonDenominator)
open RetainedInteriorRootSquare (strictInterior)
open RetainedLeftCommonCharge (chargeDenominator chargeBody)
open RetainedLeftWeightedScore (weightedChargeMass)
open RetainedPrincipalCrossedRootPayoff (principal_crossed_root_payoff_at_original_clock principal_crossed_root_payoff_at_amplitude)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (residueFold)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binary_length_correct)
open OneSidedReportScaleTerms (reportHT reportLT)
open QuarticTaylorBudgets (strictBinaryLength strictBinaryLength_positive)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem root_enclosure (y : PTm n) :
    Γ ⊢[PRAAx] le (isqrt y) (reportHT y) ⋏ le (reportHT y) (isqrt y+one) ⋏ le y (reportHT y*reportHT y) := by
  let s := isqrt y
  let h := reportHT y
  have interval : Γ ⊢[PRAAx] le s h ⋏ le h (s+one) := .andI (le_add_right _ _)
    (add_le_add_left s (GaussianRationalMonicReconstruction.monus_le_left _ _))
  refine .andI interval.andE₁ (.andI interval.andE₂ ?_)
  refine .orE (lt_or_eq_of_le (isqrt_le y)) ?_ ?_
  · have less : (lt (s*s) y :: Γ) ⊢[PRAAx] lt (s*s) y := Prf.hyp0
    have eq := (congrAdd (.eqRefl s) ((congrMonus (.eqRefl one) (eqb_of_ne (Common.ne_of_lt less))).eqTrans (monus_zero _)))
    exact le_congr (.eqRefl _) (congrMul eq.eqSymm eq.eqSymm) (le_of_lt (lt_isqrt_succ_sq y))
  · have same : ((s*s ≐ y) :: Γ) ⊢[PRAAx] s*s ≐ y := Prf.hyp0
    have eq : ((s*s ≐ y) :: Γ) ⊢[PRAAx] h ≐ s :=
      (congrAdd (.eqRefl s) ((congrMonus (.eqRefl one) (eqb_of_eq same)).eqTrans (le_refl one))).eqTrans (add_zero s)
    exact le_congr same (.eqRefl _) (le_congr (.eqRefl _) (congrMul eq.eqSymm eq.eqSymm) (le_refl (s*s)))

/-- The original report width has room for every one-step phase increment below its own height bin. -/
theorem report_smoothing_guards (y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    let h := reportHT y
    let B := reportHT (y+h)
    Γ ⊢[PRAAx] le one h ⋏ le y (h*h) ⋏ le (num 8*h) y ⋏ le (y+h) (B*B) := by
  intro h B
  let s := isqrt y
  let t := monus s (num 10)
  have hs : Γ ⊢[PRAAx] le (num 10) s := Isqrt.le_of_sq_le (le_congr (by ipra_ring) (.eqRefl _) hy)
  have atS : Γ ⊢[PRAAx] s ≐ num 10+t := eq_add_of_le hs
  have small : Γ ⊢[PRAAx] le (num 8*(s+one)) (s*s) := by
    refine le_of_eq_add (d := num 12+num 12*t+t*t) ?_
    exact (congrMul atS atS).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] (num 10+t)*(num 10+t) ≐ num 8*((num 10+t)+one)+(num 12+num 12*t+t*t)).eqTrans
        (congrAdd (congrMul (.eqRefl _) (congrAdd atS.eqSymm (.eqRefl _))) (.eqRefl _)))
  have bounds := root_enclosure (Γ := Γ) y
  have hh : Γ ⊢[PRAAx] le one h := le_trans (le_trans (Common.one_le_succ (num 9)) hs) bounds.andE₁
  have short := le_trans (mul_le_mul_left (num 8) bounds.andE₂.andE₁) (le_trans small (isqrt_le y))
  exact .andI hh (.andI bounds.andE₂.andE₂ (.andI short (root_enclosure (y+h)).andE₂.andE₂))

/-- The actual analytic report clock pays the two cutoffs in the precise way used by the crossed-root estimate. -/
theorem report_dyadic_guards (n₀ y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) :
    let T := reportLT n₀
    let h := reportHT y
    Γ ⊢[PRAAx] le one T ⋏ le y (unit T) ⋏ le (y+h) (unit (two*T)) := by
  intro T h
  let x := two*n₀
  have hT : Γ ⊢[PRAAx] le one T := strictBinaryLength_positive x
  have cap : Γ ⊢[PRAAx] le y (unit T) := le_trans hyn
    (le_trans (le_trans (Common.le_add_monus x one) (add_le_add_right _ Common.one_le_two))
      (binary_length_correct _).andE₁)
  have hwidth : Γ ⊢[PRAAx] le h y :=
    le_trans (le_congr (one_mul h) (.eqRefl _) (mul_le_mul_right h (Common.one_le_succ (num 7))))
      (report_smoothing_guards y hy).andE₂.andE₂.andE₁
  have next : Γ ⊢[PRAAx] le (y+h) (unit (succ T)) :=
    le_trans (add_le_add₂ cap (le_trans hwidth cap))
      (le_congr (.eqRefl _) ((pw_succ two T).eqTrans (by unfold unit; ipra_ring)).eqSymm (le_refl _))
  have room : Γ ⊢[PRAAx] le (succ T) (two*T) :=
    le_congr (succ_eq_add_one T).eqSymm (by ipra_ring) (add_le_add_left T hT)
  exact .andI hT (.andI cap (le_trans next (pw_le_pw_exp (Common.one_le_succ one) room)))

/-- The prescribed width and analytic clock suffice for the actual crossed-root fold at either report cutoff. -/
theorem principal_payoff_at_report_scales (p n₀ y q J L S X U : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let h := reportHT y
    let T := reportLT n₀
    let B := reportHT (y+h)
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let r := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) r ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) r))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) r))) →
    (Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      ((num 28*weightedScale p h B)*weightedChargeMass chargeBody J h q+chargeDenominator*(length R*commonRounding p y h J B))
      (chargeDenominator*commonDenominator p h J)) := by
  intro h T B R s i r hit strict cut
  have window := report_smoothing_guards y hy
  have clock := report_dyadic_guards n₀ y hy hyn
  exact principal_crossed_root_payoff_at_original_clock p y h q J L h S X U T B hq hL hS hX hU
    (le_trans (Common.one_le_succ (num 99)) hy) window.andE₁ clock.andE₁ window.andE₁ (le_refl h)
    window.andE₂.andE₁ window.andE₂.andE₂.andE₁ clock.andE₂.andE₁ clock.andE₂.andE₂
    window.andE₂.andE₂.andE₂ strict cut

/-- The exact ceiling width is at most eleven tenths of the square root, in a cleared form. -/
theorem report_width_squared (y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    let h := reportHT y
    Γ ⊢[PRAAx] le (num 10) h ⋏ le (num 100*(h*h)) (num 121*y) := by
  intro h
  let s := isqrt y
  let t := monus s (num 10)
  have hs : Γ ⊢[PRAAx] le (num 10) s := Isqrt.le_of_sq_le (le_congr (by ipra_ring) (.eqRefl _) hy)
  have atS : Γ ⊢[PRAAx] s ≐ num 10+t := eq_add_of_le hs
  have larger : Γ ⊢[PRAAx] le (num 100*((s+one)*(s+one))) (num 121*(s*s)) := by
    refine le_congr (congrMul (.eqRefl _) (congrMul (congrAdd atS.eqSymm (.eqRefl _))
      (congrAdd atS.eqSymm (.eqRefl _)))) (congrMul (.eqRefl _) (congrMul atS.eqSymm atS.eqSymm)) ?_
    exact le_of_eq_add (d := num 220*t+num 21*(t*t)) (by ipra_ring)
  have enclosure := root_enclosure (Γ := Γ) y
  exact .andI (le_trans hs enclosure.andE₁)
    (le_trans (mul_le_mul_left (num 100) (sq_le_sq enclosure.andE₂.andE₁))
      (le_trans larger (mul_le_mul_left (num 121) (isqrt_le y))))

/-- The actual root amplitude can use the original smoothing width, with the sharper large-bin endpoint sum paying the later square root. -/
theorem principal_payoff_at_report_width (p n₀ y q J L S X U : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let h := reportHT y
    let T := reportLT n₀
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let r := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) r ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) r))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) r))) →
    (Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      ((num 28*weightedScaleAt (num 8) p h h)*weightedChargeMass chargeBody J h q+
        chargeDenominator*(length R*commonRounding p y h J h))
      (chargeDenominator*commonDenominator p h J)) := by
  intro h T R s i r hit strict cut
  have window := report_smoothing_guards y hy
  have clock := report_dyadic_guards n₀ y hy hyn
  have h10 := (report_width_squared y hy).andE₁
  have peak : Γ ⊢[PRAAx] le (num 27*(h+one)) (num 4*num 8*h) := by
    have reserve : Γ ⊢[PRAAx] le (num 27) (num 5*h) :=
      le_trans (le_of_eq_add (d := num 23) (by ipra_ring : Γ ⊢[PRAAx] num 5*num 10 ≐ num 27+num 23))
        (mul_le_mul_left (num 5) h10)
    exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (num 27*h) reserve)
  have upper : Γ ⊢[PRAAx] le (y+h) ((h+one)*(h+one)) :=
    le_trans (add_le_add_right h window.andE₂.andE₁)
      (le_of_eq_add (d := h+one) (by ipra_ring))
  exact principal_crossed_root_payoff_at_amplitude (num 8) p y h q J L h S X U T h (h+one)
    (le_refl _) peak hq hL hS hX hU (le_trans (Common.one_le_succ (num 99)) hy) window.andE₁
    clock.andE₁ window.andE₁ (le_refl h) window.andE₂.andE₁ window.andE₂.andE₂.andE₁
    clock.andE₂.andE₁ clock.andE₂.andE₂ window.andE₂.andE₁ upper strict cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootReportScale
