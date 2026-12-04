import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonGeometricError

/-! The two Fourier frequencies of a real boundary coefficient against
one shifted degree of the finite complex derivative kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeFrequencies

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power power_succ power_zero bound_congr)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr)
open GaussianRationalConjugation (point point_congr point_mul point_power point_canonical)
open GaussianRationalPowerAlgebra (power_product power_add qmul_commutative qmul_shuffle norm_one unit_bounded)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalSingleSlotSum (slot)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianBalancedRadiusSyntax (unit)
open CountedDiskMixedOrbitMoments (mixedPower mixedSum dyadic_mixed_bounds)
open CountedDiskPoissonGeometricError (samples sampleCount momentError column_error target)
open CountedDiskPoissonGeometricMean (grid_column)
open RetainedHorizontalLogDerivativeSeries (argument)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shiftedKernelPower (ξ z e : PTm n) : PTm n :=
  qmul (point ξ) (power (argument ξ z) e)

/-- The single conjugate prefactor raises the negative orbit frequency by one
while leaving the query's degree unchanged. -/
theorem shifted_power (ξ z e : PTm n) :
    Γ ⊢[PRAAx] shiftedKernelPower ξ z e ≐ qmul (power z e) (point (power ξ (succ e))) := by
  let u := point ξ
  let P := power z e
  let U := power u e
  have shifted : Γ ⊢[PRAAx] qmul u U ≐ point (power ξ (succ e)) :=
    (qmul_commutative u U).eqTrans
      ((power_succ u e).eqSymm.eqTrans (point_power ξ (succ e)).eqSymm)
  exact (qmul_congr (.eqRefl u) (power_product z u e)).eqTrans
    ((qmul_associative u P U).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative u P) (.eqRefl U)).eqTrans
        ((qmul_associative P u U).eqTrans (qmul_congr (.eqRefl P) shifted))))

private theorem coefficient_factors (c b x y v : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul c x) (qmul b (qmul y v)) ≐ qmul (qmul c (qmul b y)) (qmul x v) :=
  (qmul_congr (.eqRefl _) (qmul_associative b y v).eqSymm).eqTrans
    (qmul_shuffle c x (qmul b y) v)

/-- The ordinary part pairs the boundary degree (j) with kernel
degree (e+1). The moments have opposite signs. -/
theorem ordinary_atom (ξ z c b j e : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul c (power ξ j)) (qmul b (shiftedKernelPower ξ z e)) ≐
      qmul (qmul c (qmul b (power z e))) (mixedPower ξ j (succ e)) :=
  (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (shifted_power ξ z e))).eqTrans
    (coefficient_factors c b (power ξ j) (power z e) (point (power ξ (succ e))))

/-- The conjugated part has one strictly negative frequency,
even for a constant boundary coefficient. -/
theorem conjugated_atom (ξ z c b j e : PTm n) :
    Γ ⊢[PRAAx] qmul (point (qmul c (power ξ j))) (qmul b (shiftedKernelPower ξ z e)) ≐
      qmul (qmul (point c) (qmul b (power z e))) (mixedPower ξ zero (j+succ e)) := by
  let Q := point (power ξ (j+succ e))
  have powers : Γ ⊢[PRAAx] qmul (point (power ξ j)) (point (power ξ (succ e))) ≐ Q :=
    (point_mul (power ξ j) (power ξ (succ e))).eqSymm.eqTrans
      (point_congr (power_add ξ j (succ e)).eqSymm)
  have read : Γ ⊢[PRAAx] mixedPower ξ zero (j+succ e) ≐ Q :=
    (qmul_congr (power_zero ξ) (.eqRefl Q)).eqTrans
      ((qmul_commutative qone Q).eqTrans (qmul_one_right Q (point_canonical _)))
  exact (qmul_congr (point_mul c (power ξ j)) (qmul_congr (.eqRefl _) (shifted_power ξ z e))).eqTrans
    ((coefficient_factors (point c) b (point (power ξ j)) (power z e) (point (power ξ (succ e)))).eqTrans
      (qmul_congr (.eqRefl _) (powers.eqTrans read.eqSymm)))

/-- Split the twice-real boundary power into its two shifted mixed terms. -/
theorem twice_real_atoms (ξ z c b j e : PTm n) :
    let X := qmul c (power ξ j)
    let Y := qmul b (shiftedKernelPower ξ z e)
    Γ ⊢[PRAAx] qmul (qadd X (point X)) Y ≐ qadd
      (qmul (qmul c (qmul b (power z e))) (mixedPower ξ j (succ e)))
      (qmul (qmul (point c) (qmul b (power z e))) (mixedPower ξ zero (j+succ e))) := by
  let X := qmul c (power ξ j)
  let Y := qmul b (shiftedKernelPower ξ z e)
  exact (qmul_commutative _ Y).eqTrans
    ((GaussianRationalCoefficientScaling.qmul_add Y X (point X)).eqTrans
      (qadd_congr ((qmul_commutative Y X).eqTrans (ordinary_atom ξ z c b j e))
        ((qmul_commutative Y (point X)).eqTrans (conjugated_atom ξ z c b j e))))

private theorem unit_column (a T j l : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column CountedDiskPoissonGeometricMean.gridBody l
      (sampleCount a) (CountedDiskPoissonGeometricMean.gridData (samples a T) qone j) ≐
      mixedSum (samples a T) (sampleCount a) j l := by
  let M := mixedSum (samples a T) (sampleCount a) j l
  exact (grid_column (samples a T) qone j l (sampleCount a)).eqTrans
    ((qmul_congr (GaussianRationalRoundedPower.qone_power l) (.eqRefl M)).eqTrans
      ((qmul_commutative qone M).eqTrans (qmul_one_right M (sum_canonical _ _ _))))

/-- The actual rational orbit only retains the ordinary mode when
the boundary degree is exactly the shifted kernel degree. -/
theorem ordinary_moment_error (a T j e : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (sampleCount a)) (he : Γ ⊢[PRAAx] lt (succ e) (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] distanceBounded (mixedSum (samples a T) (sampleCount a) j (succ e))
      (slot (succ e) j (naturalPoint (sampleCount a))) (momentError a) (unit T) := by
  let N := sampleCount a
  have value : Γ ⊢[PRAAx] target a qone j ≐ naturalPoint N :=
    (qmul_congr (GaussianRationalRoundedPower.qone_power j) (.eqRefl _)).eqTrans
      ((qmul_commutative qone (naturalPoint N)).eqTrans
        (qmul_one_right _ (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one))))
  have read : Γ ⊢[PRAAx] slot (succ e) j (target a qone j) ≐ slot (succ e) j (naturalPoint N) := by
    ipra_congr (slot (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, .eqRefl _, value]
  exact GaussianRationalDistanceOrder.distance_congr (unit_column a T j (succ e)) read (.eqRefl _) (.eqRefl _)
    (column_error a T qone j (succ e) (unit_bounded qone norm_one) hj he hf)

/-- The two negative frequencies never give a diagonal term. -/
theorem conjugated_moment_error (a T j e : PTm n)
    (he : Γ ⊢[PRAAx] lt (j+succ e) (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] bounded (mixedSum (samples a T) (sampleCount a) zero (j+succ e))
      (momentError a) (unit T) := by
  let E := j+succ e
  have hE : Γ ⊢[PRAAx] le one E := le_trans (Common.one_le_succ e) (le_add_left (succ e) j)
  have read : Γ ⊢[PRAAx] mixedSum (samples a T) (sampleCount a) zero (E+zero) ≐
      mixedSum (samples a T) (sampleCount a) zero E := by
    ipra_congr (mixedSum (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _, .eqRefl _, .eqRefl _, (show Γ ⊢[PRAAx] E+zero ≐ E by ipra_ring)]
  exact bound_congr read (.eqRefl _) (.eqRefl _)
    (dyadic_mixed_bounds a T E zero hE he hf).andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeFrequencies
