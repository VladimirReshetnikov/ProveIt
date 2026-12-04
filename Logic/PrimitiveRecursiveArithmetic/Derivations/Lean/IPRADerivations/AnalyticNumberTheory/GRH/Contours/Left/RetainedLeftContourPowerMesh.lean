import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalPhaseMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightRational
import IPRADerivations.Analysis.Names.LogisticName

/-! # The original left kernel numerator on adjacent refinement rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourPowerMesh

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale oneCode)
open ComplexQuarticVariation (weight weight_bound weightedPhase)
open GaussianGammaFiniteApproximantName (logF)
open GaussianRationalHorner (qmul positive_product ofGaussian)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalReciprocal (bounded_difference_one bounded_product_one bound_congr)
open RetainedHorizontalContourKernel (powerSample)
open RetainedRightContourKernelError (phaseBudget)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weight_cap (p a S N : PTm n) : Γ ⊢[PRAAx] bounded (weight p a S N) one one :=
  bounded_radius_mono _ _ _ _ _ (unit_positive p) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (rw_le p a S N))
    (weight_bound p a S N)

/-- Scaling the mesh preserves the literal rounded real-power factor
at every common precision because it preserves the rational exponent. -/
theorem real_weight_scale (p N L S K : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] weight p (monus (two*(K*S)) (K*L)) (K*S) N ≐ weight p (monus (two*S) L) S N := by
  let a := monus (two*S) L
  let b := monus (two*(K*S)) (K*L)
  have e : Γ ⊢[PRAAx] b ≐ K*a :=
    (congrMonus (show Γ ⊢[PRAAx] two*(K*S) ≐ K*(two*S) by ipra_ring) (.eqRefl _)).eqTrans
      (LogisticName.monus_scale (two*S) L K)
  have cross : Γ ⊢[PRAAx] b*S ≐ a*(K*S) :=
    (congrMul e (.eqRefl _)).eqTrans (by ipra_ring)
  have rw := rw_equivalent_exponents p N (positive_product _ _ hK hS) hS cross
  ipra_congr (ofGaussian (scale (var 0) oneCode) (var 1) : PTm 2)
    with [rw,.eqRefl (unit p)] using [weight]

def powerCost (p N S : PTm n) : PTm n :=
  pw N (num 3)*(num 9*GaussianNameBounds.U logF N*unit p*unit p+S*(unit p+unit p))

def errorDenominator (p S : PTm n) : PTm n := S*unit p*unit p

theorem error_denominator_positive (p S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le one (errorDenominator p S) :=
  positive_product _ _ (positive_product _ _ hS (unit_positive p)) (unit_positive p)

/-- Movement of the actual Gaussian power sample inside a refined
left-contour cell, including its literal rounded positive factor. -/
theorem power_sample_distance (p N L S U K j H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hj : Γ ⊢[PRAAx] lt j (K*(two*U))) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hlog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF N) S) :
    Γ ⊢[PRAAx] distanceBounded (powerSample p N (K*L) (K*S) j (K*U))
      (powerSample p N L S (quo j K) U) (powerCost p N S) (errorDenominator p S) := by
  let a := monus (two*S) L
  let b := monus (two*(K*S)) (K*L)
  let A := pw N (num 3)
  let w := weight p a S N
  let f := ComplexPhase.sample p N (K*U) j (K*S)
  let c := ComplexPhase.sample p N U (quo j K) S
  have hD := error_denominator_positive p S hS
  have d := RetainedVerticalPhaseMesh.phase_cell_distance p p N S U K j H hN hS hK hj hU hlog
  have d' := distance_mul_left_one hD (weight_cap p a S N) d
  have fg : Γ ⊢[PRAAx] powerSample p N (K*L) (K*S) j (K*U) ≐ qmul (naturalPoint A) (qmul w f) :=
    (natScale_as_product A (qmul (weight p b (K*S) N) f)).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
        (GaussianRationalSyntheticDivision.qmul_congr (real_weight_scale p N L S K hS hK) (.eqRefl _)))
  exact distance_congr fg.eqSymm (natScale_as_product A (qmul w c)).eqSymm
    (by dsimp only [powerCost,A]; ipra_ring) (.eqRefl _)
    (distance_mul_left_one hD (natural_point_bound A) d')

def kernelNumerator (p y h L S a b : PTm n) : PTm n :=
  qsub (powerSample p (y+h) L S a b) (powerSample p y L S a b)

private theorem power_bound (p N L S a b : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (powerSample p N L S a b) (num 3*pw N (num 3)) one := by
  let w := weight p (monus (two*S) L) S N
  let A := pw N (num 3)
  let f := ComplexPhase.sample p N b a S
  have wbound := weight_cap (Γ := Γ) p (monus (two*S) L) S N
  have fb := ComplexPhaseMagnitude.sample_bound_three p N b a S (.andI hN hS)
  exact bound_congr (natScale_as_product A (qmul w f)).eqSymm (by dsimp only [A]; ipra_ring) (.eqRefl _)
    (bounded_product_one (natural_point_bound A) (bounded_product_one wbound fb))

theorem kernel_numerator_bound (p y h L S a b : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (kernelNumerator p y h L S a b) (num 3*phaseBudget y h) one :=
  bound_congr (.eqRefl _) (by dsimp only [phaseBudget]; ipra_ring) (.eqRefl _)
    (bounded_difference_one (power_bound p (y+h) L S a b (le_trans hy (le_add_right _ _)) hS)
      (power_bound p y L S a b hy hS))

theorem kernel_numerator_distance (p y h L S U K j H : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hj : Γ ⊢[PRAAx] lt j (K*(two*U))) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hylog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF y) S)
    (hYlog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF (y+h)) S) :
    Γ ⊢[PRAAx] distanceBounded (kernelNumerator p y h (K*L) (K*S) j (K*U))
      (kernelNumerator p y h L S (quo j K) U) (powerCost p (y+h) S+powerCost p y S) (errorDenominator p S) :=
  GaussianNamedDifference.difference_distance _ _ _ _ _ _ _ (error_denominator_positive p S hS)
    (power_sample_distance p (y+h) L S U K j H (le_trans hy (le_add_right _ _)) hS hK hj hU hYlog)
    (power_sample_distance p y L S U K j H hy hS hK hj hU hylog)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourPowerMesh
