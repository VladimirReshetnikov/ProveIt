import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskSlopes

/-! Pointwise normalization of the marked boundary factors and the lower
control of the product's constant multiplier from its center value. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskAffineProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (canonical qadd qmul qmul_canonical)
open GaussianRationalMetric (bounded bounded_of_cleared qnormSq subst_qnormSq)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr)
open GaussianRationalProductWitness (qnormSq_congr norm_multiply)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (select select_one select_zero)
open RetainedHorizontalCostDiskMask (diskBit clearedDistanceSquare clearedRadiusSquare)
open RetainedRadiusMark (radiusMark radius_mark_partition_at)
open RetainedHorizontalSelectedDiskSlopes
  (affine displacement numerator denominator displacement_represents displacement_square denominator_square
   denominator_positive slope insideSlope outsideSlope inside_factor_norm outside_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def centerFactor (J R a r : PTm n) (top : Bool) : PTm n :=
  select (diskBit J R a r top) (displacement J R a r top) qone

/-- At an actual selected root the center displacement has norm at most
one. An omitted root contributes its exact center displacement. -/
theorem center_norm_le (J R i : PTm n) (top : Bool) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let a := radiusMark J R top
    let r := entry R i
    Γ ⊢[PRAAx] rationalLE (qnormSq (displacement J R a r top)) (qnormSq (centerFactor J R a r top)) := by
  let a := radiusMark J R top
  let r := entry R i
  let v := displacement J R a r top
  let t := centerFactor J R a r top
  refine .orE (radius_mark_partition_at J R i top hi) ?_ ?_
  · let F := diskBit J R a r top ≐ one ⋏ lt (clearedDistanceSquare J R r top) (clearedRadiusSquare J R a r top)
    have h : F :: Γ ⊢[PRAAx] F := Prf.hyp0
    have read : F :: Γ ⊢[PRAAx] t ≐ qone := select_one _ _ _ h.andE₁
    let E := denominator J R a r top
    have hE := denominator_positive (Γ := F :: Γ) J R a r top
    have denominatorRead : F :: Γ ⊢[PRAAx] clearedRadiusSquare J R a r top ≐ E*E :=
      (denominator_square J R a r top).eqSymm
    have cmp : F :: Γ ⊢[PRAAx] le (ComplexLogarithmRemainder.normSq (numerator J R r top)) (E*E) :=
      le_congr (displacement_square J R r top).eqSymm denominatorRead (le_of_lt h.andE₂)
    have hv : F :: Γ ⊢[PRAAx] bounded v one one := bounded_of_cleared v (numerator J R r top) E one one
      hE (le_refl one) (displacement_represents J R a r top)
      (le_congr (by ipra_ring) (by ipra_ring) cmp)
    have unit : F :: Γ ⊢[PRAAx] qnormSq (qone : PTm n) ≐ GaussianRationalMetric.squaredTolerance one one :=
      GaussianRationalPowerAlgebra.norm_one.eqTrans
        (RationalNonnegativePowers.fraction_congr (one_mul one).eqSymm (one_mul one).eqSymm)
    exact rationalLE_congr (.eqRefl _) (unit.eqSymm.eqTrans (GaussianRationalProductWitness.qnormSq_congr read).eqSymm) hv
  · let F := diskBit J R a r top ≐ zero ⋏ lt (clearedRadiusSquare J R a r top) (clearedDistanceSquare J R r top)
    have h : F :: Γ ⊢[PRAAx] F := Prf.hyp0
    have read : F :: Γ ⊢[PRAAx] t ≐ v := select_zero _ _ _ h.andE₁
    exact rationalLE_congr (.eqRefl _) (GaussianRationalProductWitness.qnormSq_congr read).eqSymm
      (RationalArgmin.reflexive (qnormSq v))

/-- On the rational unit circle the true factor and the affine logarithm
factor have exactly the expected squared norms, also at omitted roots. -/
theorem boundary_norm (J R i ξ : PTm n) (top : Bool) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hc : Γ ⊢[PRAAx] canonical ξ) (hu : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    let a := radiusMark J R top
    let r := entry R i
    Γ ⊢[PRAAx] qnormSq (qadd ξ (displacement J R a r top)) ≐
      qnormSq (qmul (centerFactor J R a r top) (affine (slope J R a r top) ξ)) := by
  let a := radiusMark J R top
  let r := entry R i
  let v := displacement J R a r top
  let t := centerFactor J R a r top
  let s := slope J R a r top
  let b := diskBit J R a r top
  refine .orE (radius_mark_partition_at J R i top hi) ?_ ?_
  · let F := b ≐ one ⋏ lt (clearedDistanceSquare J R r top) (clearedRadiusSquare J R a r top)
    have h : F :: Γ ⊢[PRAAx] F := Prf.hyp0
    have s' : F :: Γ ⊢[PRAAx] s ≐ insideSlope J R a r top := select_one _ _ _ h.andE₁
    have t' : F :: Γ ⊢[PRAAx] t ≐ qone := select_one _ _ _ h.andE₁
    have f := qadd_congr (.eqRefl qone) (qmul_congr s' (.eqRefl ξ))
    have read : F :: Γ ⊢[PRAAx] qmul t (affine s ξ) ≐ affine (insideSlope J R a r top) ξ :=
      (qmul_congr t' f).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right _ (GaussianRationalHorner.qadd_canonical _ _)))
    exact (inside_factor_norm J R a r ξ top hc.wk hu.wk).eqTrans
      (GaussianRationalProductWitness.qnormSq_congr read.eqSymm)
  · let F := b ≐ zero ⋏ lt (clearedRadiusSquare J R a r top) (clearedDistanceSquare J R r top)
    have h : F :: Γ ⊢[PRAAx] F := Prf.hyp0
    have s' : F :: Γ ⊢[PRAAx] s ≐ outsideSlope J R a r top := select_zero _ _ _ h.andE₁
    have t' : F :: Γ ⊢[PRAAx] t ≐ v := select_zero _ _ _ h.andE₁
    have f := qadd_congr (.eqRefl qone) (qmul_congr s' (.eqRefl ξ))
    have read := (qmul_congr t' f).eqTrans (outside_factor J R a r ξ top h.andE₂ hc.wk)
    exact GaussianRationalProductWitness.qnormSq_congr read.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskAffineProduct
