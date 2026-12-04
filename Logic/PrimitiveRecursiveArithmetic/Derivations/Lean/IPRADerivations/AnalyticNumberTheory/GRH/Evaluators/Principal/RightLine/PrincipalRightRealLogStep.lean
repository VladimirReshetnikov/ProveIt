import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterNamedRationalPower
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.Analysis.Exponential.Names.LocalEstimates.GaussianNamedExponentialLinearRate
import IPRADerivations.Analysis.Names.Rates.Perturbations.GaussianNamedSmallPerturbationTransport

/-! Linearization of the harmonic exponential at a positive real mesh step. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRealLogStep

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexPhase (logSample subst_logSample)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded subst_radiusNumerator subst_radiusPoint)
open GaussianExponentialRadiusIndependence (independent_radii_proper)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaFiniteApproximantName
  (logF logExponentF logExponentData log_exponent_regular log_regular exponential_input log_sample_at)
open GaussianNameEquivalence (cross_diagonal_at cross_refl cross_trans point_at_later)
open GaussianNameRingLaws (oneF one_at one_fast add_sample_error sum_right_error)
open GaussianNamedExponentialLinearRate (smallSamples linearF linearData)
open GaussianNamedSmallPerturbationTransport (product_at productClock)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_radius_scale distance_triangle_same)
open GaussianRationalHorner (canonical positive_product qadd qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product qone)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open NonprincipalHarmonicLogDyadicBound (log_sample_bounded)
open RawCharacterNamedRationalPower (weightSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The linear term from the literal harmonic logarithm and the negative real mesh step. -/
def logStep (p N D : PTm n) : PTm n :=
  qmul (qnegative (radiusPoint one D)) (logSample p N)

ipra_subst logStep [subst_radiusPoint,subst_logSample,one,PTm.subst_succ,PTm.subst_zero]

private def stepData (N D : PTm n) : PTm n := logExponentData (radiusNumerator one) D N

ipra_subst stepData [logExponentData,subst_radiusNumerator,one,PTm.subst_succ,PTm.subst_zero]

private def logClock (p N D : PTm n) : PTm n :=
  productClock logF constantF N (qnegative (radiusPoint one D)) p

private theorem step_at (p N D : PTm n) :
    Γ ⊢[PRAAx] ap2 logExponentF p (stepData N D) ≐ logStep (logClock p N D) N D := by
  let d := qnegative (radiusPoint one D)
  let k := logClock p N D
  exact (product_at logF constantF N d p).eqTrans
    ((qmul_congr (log_sample_at k N) (constant_at k d)).eqTrans (qmul_commutative _ _))

theorem log_step_bound (p N D B : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] bounded (logStep p N D) B D :=
  bound_congr (.eqRefl _) (one_mul _) (Common.mul_one_right _)
    (bounded_product _ _ one D B one hD (le_refl one)
      (bounded_negative _ _ _ hD (radius_bounded one D hD)) (log_sample_bounded p N B hN hB))

private theorem step_source (N D B : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    Γ ⊢[PRAAx] GaussianNamedExponentialLinearRate.source logExponentF (stepData N D) B D := by
  refine .andI hD (.andI hBD (.andI (log_exponent_regular _ _ _ hN) (.allI ?_)))
  let s (x : PTm n) := Syn.shift x
  let Δ := Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let d := qnegative (radiusPoint one (s D))
  let c := logSample (logClock i (s N) (s D)) (s N)
  have hn := Order.shift_one_le hN
  have hd := Order.shift_one_le hD
  have hB' : Δ ⊢[PRAAx] le (s N) (unit (s B)) := by
    simpa only [s,Δ,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift
  have read := step_at (Γ := Δ) i (s N) (s D)
  have cap := bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (log_step_bound _ _ _ _ hn hd hB')
  have can := GaussianRationalHorner.canonical_congr read (qmul_canonical d c)
  simpa only [smallSamples,s,Δ,i,Syn.shift,subst_stepData] using
    (Prf.andI cap can : Δ ⊢[PRAAx] bounded (ap2 logExponentF i (stepData (s N) (s D))) (s B) (s D) ⋏
      canonical (ap2 logExponentF i (stepData (s N) (s D))))

private theorem log_step_later (p k N D : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hD : Γ ⊢[PRAAx] le one D) (hpk : Γ ⊢[PRAAx] le p k) :
    Γ ⊢[PRAAx] distanceBounded (logStep k N D) (logStep p N D) two (unit p) := by
  have later := distance_congr (log_sample_at k N) (log_sample_at p N) (.eqRefl _) (.eqRefl _)
    (point_at_later logF N p k (log_regular N hN) hpk)
  have hp := unit_positive (Γ := Γ) p
  have close := distance_congr (.eqRefl _) (.eqRefl _) (one_mul two) (.eqRefl _)
    (distance_mul_left hD hp (bounded_negative _ _ _ hD (radius_bounded one D hD)) later)
  exact distance_radius_mono_den hp (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit p) hD)) close

private theorem log_step_at_precision (p N D : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] distanceBounded (ap2 logExponentF p (stepData N D)) (logStep p N D) two (unit p) :=
  distance_congr (step_at p N D).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (log_step_later p (logClock p N D) N D hN hD (le_add_right _ _))

/-- The named weight at 1/D agrees with one minus the sampled log divided by D.
The harmonic logarithm is read at the same requested clock as the exponential sample. -/
theorem real_step_linear (p N D B : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    Γ ⊢[PRAAx] distanceBounded (weightSample p N one D) (qadd qone (logStep p N D))
      ((B*B)*unit p+num 12*(D*D)) ((D*D)*unit p) := by
  let f := logExponentF
  let x := stepData N D
  let F := GaussianRadiusExponentialName.nameF f
  let y := GaussianRadiusExponentialName.data one x
  let v := ap2 f p x
  let DD := D*D
  let U := unit p
  have hp := unit_positive (Γ := Γ) p
  have hDD := positive_product D D hD hD
  have hreg := log_exponent_regular (radiusNumerator one) D N hN
  have hsmall := step_source N D B hN hD hB hBD
  have narrow := GaussianExponentialRadiusIndependence.independent_radii_proper f f _ one x x
    (exponential_input f x hreg) (GaussianNamedExponentialLinearRate.unit_input f x B D hsmall)
    (cross_refl f x hreg)
  have hcross := cross_trans _ _ _ _ _ _
    (RawCharacterNamedAnchorExponential.exponential_literal_cross N (radiusNumerator one) D hN) narrow
  have left : Γ ⊢[PRAAx] distanceBounded (weightSample p N one D) (ap2 F p y) (two*DD) (DD*U) :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm U DD)
      (distance_radius_scale hp hDD (cross_diagonal_at p hcross))
  have diag := GaussianNamedExponentialLinearRate.diagonal f x B D p hsmall
  have add := distance_congr (.eqRefl _) (qadd_congr (one_at p zero) (.eqRefl v)) (.eqRefl _) (.eqRefl _)
    (add_sample_error oneF f zero x p (one_fast zero) hreg)
  have e := sum_right_error qone v (logStep p N D) two U hp (log_step_at_precision p N D hN hD)
  have right := distance_triangle_same _ _ _ _ _ _ hp add e
  have close := distance_triangle_same _ _ _ _ _ _ (positive_product _ _ hDD hp)
    (distance_triangle_same _ _ _ _ _ _ (positive_product _ _ hDD hp) left diag)
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm U DD) (distance_radius_scale hp hDD right))
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (by dsimp only [GaussianNamedLipschitzRate.diagonalNumerator,GaussianNameRingLaws.three,DD,U]; ipra_ring)
    (.eqRefl _) close

/-- The clock may be chosen independently later for the exponential factor. -/
theorem real_step_linear_later (p k N D B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le N (unit B))
    (hBD : Γ ⊢[PRAAx] le B D) (hpk : Γ ⊢[PRAAx] le p k) :
    Γ ⊢[PRAAx] distanceBounded (weightSample k N one D) (qadd qone (logStep p N D))
      ((B*B)*unit p+num 14*(D*D)) ((D*D)*unit p) := by
  let DD := D*D
  let U := unit p
  let V := unit k
  have hDD := positive_product (Γ := Γ) D D hD hD
  have hp := unit_positive (Γ := Γ) p
  have hk := unit_positive (Γ := Γ) k
  have hU : Γ ⊢[PRAAx] le U V := unit_monotone hpk
  have cross : Γ ⊢[PRAAx]
      le (((B*B)*V+num 12*DD)*(DD*U)) (((B*B)*U+num 12*DD)*(DD*V)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add_right ((B*B)*U*V*DD) (mul_le_mul_left (num 12*DD*DD) hU))
  have small := distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ hDD hk) (positive_product _ _ hDD hp) cross
    (real_step_linear k N D B hN hD hB hBD)
  have linear := sum_right_error qone (logStep k N D) (logStep p N D) two U hp
    (log_step_later p k N D hN hD hpk)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [DD,U]; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (positive_product _ _ hDD hp) small
      (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm U DD) (distance_radius_scale hp hDD linear)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRealLogStep
