import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootPowerCap
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinWeights

/-! The large-height part of the residue kernel budget, on the original root sample. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootLargeBin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_difference bounded_product)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalSyntheticDivision (qmul_congr)
open RetainedHorizontalContourGeometry (kernelDenominator)
open RetainedHorizontalContourKernel (kernel powerSample)
open RetainedRectangleResidueSampling (rootKernel)
open RetainedInteriorRootSquare (strictInterior imagPositive imagNegative)
open RetainedInteriorKernelCoordinates (rootAbscissa root_kernel_at coordinate_bounds)
open RetainedCrossedRootBin (binIndex realCut crossed_bin_kernel_geometry)
open RetainedCrossedRootPowerCap (power_sample_at_double_cut)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At a positive bin index, the same kernel row as the residue fold has
its `4H/j²` cap with an explicit endpoint square-root and phase allowance. -/
theorem root_kernel_large_bin_bound_sharp (p y h J S X U L H B r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hL : Γ ⊢[PRAAx] le one L)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r) (cut : Γ ⊢[PRAAx] realCut J L r)
    (hj : Γ ⊢[PRAAx] le one (binIndex r))
    (hdyadic : Γ ⊢[PRAAx] le (y+h) (unit (two*L))) (hsqrt : Γ ⊢[PRAAx] le (y+h) (B*B))
    (hsmall : Γ ⊢[PRAAx] le h y) (hH : Γ ⊢[PRAAx] le y (h*H)) :
    let j := binIndex r
    Γ ⊢[PRAAx] bounded (rootKernel p y h J r) ((num 9*B*(unit p+two))*(num 3*H))
      ((num 8*unit p)*(j*j)) := by
  intro j
  let x := rootAbscissa J r
  let d := rawDen r
  let a := imagPositive r
  let b := imagNegative r
  let Y := y+h
  let E := num 8*unit p
  let D := h*(j*j)
  let Z := j*j
  let A := (num 9*(Y+y))*B*(unit p+two)
  let z := qsub (powerSample p Y x d a b) (powerSample p y x d a b)
  have hY : Γ ⊢[PRAAx] le one Y := le_trans hy (le_add_right y h)
  have hd := raw_den_positive (Γ := Γ) r
  have hE := positive_product (Γ := Γ) (num 8) (unit p) (Common.one_le_succ (num 7)) (unit_positive p)
  have hZ : Γ ⊢[PRAAx] le one Z := positive_product _ _ hj hj
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hh hZ
  have hx := (coordinate_bounds J S X U (succ J) r hS hX hU hi).andE₂.andE₁
  have geom := crossed_bin_kernel_geometry J S X U L h r hS hX hU hL hi cut
  have den := GaussianRationalLowerBounds.inverse_bound (kernelDenominator h x d a b) D one hD (le_refl one)
    geom.andE₂.andE₂.andE₂
  have py := power_sample_at_double_cut p y x d a b L B hy hd hL hx cut
    (le_trans (le_add_right y h) hdyadic) (le_trans (le_add_right y h) hsqrt)
  have pY := power_sample_at_double_cut p Y x d a b L B hY hd hL hx cut hdyadic hsqrt
  have sum : Γ ⊢[PRAAx] bounded z A E :=
    bounded_radius_mono _ _ _ _ _ (positive_product E E hE hE) hE
      (le_of_eq_add (d := zero) (by dsimp only [A]; ipra_ring))
      (bounded_difference _ _ _ _ _ _ hE hE pY py)
  have prod : Γ ⊢[PRAAx] bounded (rootKernel p y h J r) A (E*D) :=
    bound_congr (root_kernel_at p y h J r).eqSymm (Common.mul_one_right A) (.eqRefl _)
      (bounded_product _ _ _ _ _ _ hE hD sum den)
  have growth : Γ ⊢[PRAAx] le (Y+y) (num 3*(h*H)) := by
    have first : Γ ⊢[PRAAx] le (Y+y) (num 3*y) :=
      le_congr (by dsimp only [Y]; ipra_ring) (by ipra_ring) (add_le_add_left (two*y) hsmall)
    exact le_trans first (mul_le_mul_left (num 3) hH)
  have pay : Γ ⊢[PRAAx] le (A*(E*Z)) (((num 9*B*(unit p+two))*(num 3*H))*(E*D)) :=
    le_congr (by dsimp only [A]; ipra_ring) (by dsimp only [D,Z]; ipra_ring)
      (mul_le_mul_left (num 9*B*(unit p+two)*(E*Z)) growth)
  exact bounded_radius_mono _ _ _ _ _ (positive_product E D hE hD) (positive_product E Z hE hZ) pay prod

/-- The original high-bin envelope also follows from the sharper endpoint sum. -/
theorem root_kernel_large_bin_bound_double (p y h J S X U L H B r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hL : Γ ⊢[PRAAx] le one L)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r) (cut : Γ ⊢[PRAAx] realCut J L r)
    (hj : Γ ⊢[PRAAx] le one (binIndex r))
    (hdyadic : Γ ⊢[PRAAx] le (y+h) (unit (two*L))) (hsqrt : Γ ⊢[PRAAx] le (y+h) (B*B))
    (hsmall : Γ ⊢[PRAAx] le h y) (hH : Γ ⊢[PRAAx] le y (h*H)) :
    let j := binIndex r
    Γ ⊢[PRAAx] bounded (rootKernel p y h J r) ((num 9*B*(unit p+two))*(num 4*H))
      ((num 8*unit p)*(j*j)) := by
  intro j
  let A := num 9*B*(unit p+two)
  let E := (num 8*unit p)*(j*j)
  have den : Γ ⊢[PRAAx] le one E := positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 7)) (unit_positive p)) (positive_product _ _ hj hj)
  refine bounded_radius_mono _ _ E _ E den den ?_
    (root_kernel_large_bin_bound_sharp p y h J S X U L H B r hy hh hS hX hU hL hi cut hj hdyadic hsqrt hsmall hH)
  change Γ ⊢[PRAAx] le ((A*(num 3*H))*E) ((A*(num 4*H))*E)
  exact le_of_eq_add (d := A*H*E) (by ipra_ring)

/-- Transfer the high-bin estimate to the exact common denominator of the
original three-branch harmonic bin weights. -/
theorem root_kernel_at_original_upper_weight_double (p y h J S X U L H B r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hL : Γ ⊢[PRAAx] le one L)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r) (cut : Γ ⊢[PRAAx] realCut J L r)
    (hpos : Γ ⊢[PRAAx] le one H) (hbin : Γ ⊢[PRAAx] le H (binIndex r))
    (hdyadic : Γ ⊢[PRAAx] le (y+h) (unit (two*L))) (hsqrt : Γ ⊢[PRAAx] le (y+h) (B*B))
    (hsmall : Γ ⊢[PRAAx] le h y) (hH : Γ ⊢[PRAAx] le y (h*H)) :
    let j := binIndex r
    Γ ⊢[PRAAx] bounded (rootKernel p y h J r)
      ((num 9*B*(unit p+two))*RetainedLeftBinWeights.weightNumerator J H j)
      ((num 8*unit p)*RetainedLeftBinWeights.weightDenominator J) := by
  intro j
  let W := RetainedLeftBinWeights.weightNumerator J H j
  let D := RetainedLeftBinWeights.weightDenominator J
  let A := num 9*B*(unit p+two)
  let E := num 8*unit p
  have hj : Γ ⊢[PRAAx] le one j := le_trans hpos hbin
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 7)) (unit_positive p)
  have hD := RetainedLeftBinWeights.weight_denominator_positive (Γ := Γ) J
  have bins := RetainedCrossedRootBin.crossed_bin_bounds J S X U r hU hi
  have weight : Γ ⊢[PRAAx] (j*j)*W ≐ (num 4*H)*D :=
    RetainedLeftBinWeights.weight_numerator_above J H j hj hbin bins.andE₁
  have pay : Γ ⊢[PRAAx] le ((A*(num 4*H))*(E*D)) ((A*W)*(E*(j*j))) :=
    le_of_eq_add (d := zero) ((by ipra_ring : Γ ⊢[PRAAx] (A*W)*(E*(j*j)) ≐
      (A*E)*((j*j)*W)).eqTrans ((congrMul (.eqRefl _) weight).eqTrans (by ipra_ring)))
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hE (positive_product _ _ hj hj))
    (positive_product _ _ hE hD) pay
    (root_kernel_large_bin_bound_double p y h J S X U L H B r hy hh hS hX hU hL hi cut hj hdyadic hsqrt hsmall hH)

/-- The actual high-bin weight has leading coefficient `27/32`, using the
exact endpoint sum `Y+y≤3hH`. -/
theorem root_kernel_at_original_upper_weight_sharp (p y h J S X U L H B r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hL : Γ ⊢[PRAAx] le one L)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r) (cut : Γ ⊢[PRAAx] realCut J L r)
    (hpos : Γ ⊢[PRAAx] le one H) (hbin : Γ ⊢[PRAAx] le H (binIndex r))
    (hdyadic : Γ ⊢[PRAAx] le (y+h) (unit (two*L))) (hsqrt : Γ ⊢[PRAAx] le (y+h) (B*B))
    (hsmall : Γ ⊢[PRAAx] le h y) (hH : Γ ⊢[PRAAx] le y (h*H)) :
    let j := binIndex r
    Γ ⊢[PRAAx] bounded (rootKernel p y h J r)
      ((num 27*B*(unit p+two))*RetainedLeftBinWeights.weightNumerator J H j)
      ((num 32*unit p)*RetainedLeftBinWeights.weightDenominator J) := by
  intro j
  let W := RetainedLeftBinWeights.weightNumerator J H j
  let D := RetainedLeftBinWeights.weightDenominator J
  let A := num 9*B*(unit p+two)
  let E := num 8*unit p
  have hj : Γ ⊢[PRAAx] le one j := le_trans hpos hbin
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 7)) (unit_positive p)
  have hD := RetainedLeftBinWeights.weight_denominator_positive (Γ := Γ) J
  have bins := RetainedCrossedRootBin.crossed_bin_bounds J S X U r hU hi
  have weight : Γ ⊢[PRAAx] (j*j)*W ≐ (num 4*H)*D :=
    RetainedLeftBinWeights.weight_numerator_above J H j hj hbin bins.andE₁
  have pay : Γ ⊢[PRAAx] le ((A*(num 3*H))*((num 32*unit p)*D))
      (((num 27*B*(unit p+two))*W)*(E*(j*j))) := by
    refine le_of_eq_add (d := zero) ?_
    exact (by dsimp only [E]; ipra_ring : Γ ⊢[PRAAx] (((num 27*B*(unit p+two))*W)*(E*(j*j))) ≐
      (num 216*B*(unit p+two)*unit p)*((j*j)*W)).eqTrans
      ((congrMul (.eqRefl _) weight).eqTrans (by dsimp only [A]; ipra_ring))
  have den := positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 31)) (unit_positive p)) hD
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hE (positive_product _ _ hj hj)) den pay
    (root_kernel_large_bin_bound_sharp p y h J S X U L H B r hy hh hS hX hU hL hi cut hj hdyadic hsqrt hsmall hH)

private theorem unit_le_double (L : PTm n) : Γ ⊢[PRAAx] le (unit L) (unit (two*L)) :=
  pw_le_pw_exp (Common.one_le_succ one)
    (le_congr (.eqRefl _) (by ipra_ring) (le_add_right L L))

theorem root_kernel_large_bin_bound (p y h J S X U L H B r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hL : Γ ⊢[PRAAx] le one L)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r) (cut : Γ ⊢[PRAAx] realCut J L r)
    (hj : Γ ⊢[PRAAx] le one (binIndex r))
    (hdyadic : Γ ⊢[PRAAx] le (y+h) (unit L)) (hsqrt : Γ ⊢[PRAAx] le (y+h) (B*B))
    (hsmall : Γ ⊢[PRAAx] le h y) (hH : Γ ⊢[PRAAx] le y (h*H)) :
    let j := binIndex r
    Γ ⊢[PRAAx] bounded (rootKernel p y h J r) ((num 9*B*(unit p+two))*(num 4*H))
      ((num 8*unit p)*(j*j)) :=
  root_kernel_large_bin_bound_double p y h J S X U L H B r hy hh hS hX hU hL hi cut hj
    (le_trans hdyadic (unit_le_double L)) hsqrt hsmall hH

theorem root_kernel_at_original_upper_weight (p y h J S X U L H B r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hL : Γ ⊢[PRAAx] le one L)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r) (cut : Γ ⊢[PRAAx] realCut J L r)
    (hpos : Γ ⊢[PRAAx] le one H) (hbin : Γ ⊢[PRAAx] le H (binIndex r))
    (hdyadic : Γ ⊢[PRAAx] le (y+h) (unit L)) (hsqrt : Γ ⊢[PRAAx] le (y+h) (B*B))
    (hsmall : Γ ⊢[PRAAx] le h y) (hH : Γ ⊢[PRAAx] le y (h*H)) :
    let j := binIndex r
    Γ ⊢[PRAAx] bounded (rootKernel p y h J r)
      ((num 9*B*(unit p+two))*RetainedLeftBinWeights.weightNumerator J H j)
      ((num 8*unit p)*RetainedLeftBinWeights.weightDenominator J) :=
  root_kernel_at_original_upper_weight_double p y h J S X U L H B r hy hh hS hX hU hL hi cut hpos hbin
    (le_trans hdyadic (unit_le_double L)) hsqrt hsmall hH

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootLargeBin
