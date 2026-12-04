import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalExteriorClearance

/-! The derivative of the finite circle kernel at the original horizontal query. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul represents represents_rescale positive_product)
open GaussianRationalMetric (qsub qnormSq bounded qsub_represents qnormSq_represents
  comparison_to_cleared bounded_to_cleared)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product)
open GaussianRationalLowerBounds (lower lower_from_representation inverse_bound)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalPowerAlgebra (unit_bounded)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRootAlgebra (sub re_sub im_sub re_scale im_scale)
open ComplexLogarithmRemainder (normSq normSq_eval scale)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalArgmin (rationalLE_congr reflexive)
open RetainedHorizontalCostDiskMask (center radiusNumerator radiusDenominator)
open RetainedHorizontalContourFold (queryRows)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalMarkSearch (findMark)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The selected radius places the original horizontal strip within radius
`19/20` in the corresponding unit circle. -/
def normalizedQuery (J R a p : PTm n) (top : Bool) : PTm n :=
  qmul (radiusPoint (radiusDenominator R) (radiusNumerator R a)) (qsub p (center J top))

/-- The inverse selected radius maps the physical bin displacement into
the fixed inner disk of the normalized circle. -/
theorem scale_query_bound (R a v : PTm n)
    (hv : Γ ⊢[PRAAx] bounded v (num 233) (num 128)) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint (radiusDenominator R) (radiusNumerator R a)) v)
      (num 19) (num 20) := by
  let L := length R+two
  let A := radiusNumerator R a
  let B := radiusDenominator R
  have hA : Γ ⊢[PRAAx] le one A := by
    change Γ ⊢[PRAAx] le one (num 615*L+a+one)
    exact le_add_left _ _
  have h128 : Γ ⊢[PRAAx] le one (num 128 : PTm n) := Common.one_le_succ (num 127)
  have h20 : Γ ⊢[PRAAx] le one (num 20 : PTm n) := Common.one_le_succ (num 19)
  have order : Γ ⊢[PRAAx] le ((B*num 233)*num 20) (num 19*(A*num 128)) := by
    apply le_of_eq_add (d := num 4480*L+num 2432*(a+one))
    dsimp only [A,B,radiusNumerator,radiusDenominator,L]
    ipra_ring
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (positive_product _ _ hA h128) h20 order
    (bounded_product _ _ _ _ _ _ hA h128 (radius_bounded B A hA) hv)

theorem normalized_query_bound (J R a p : PTm n) (top : Bool)
    (hp : Γ ⊢[PRAAx] bounded (qsub p (center J top)) (num 233) (num 128)) :
    Γ ⊢[PRAAx] bounded (normalizedQuery J R a p top) (num 19) (num 20) :=
  scale_query_bound R a (qsub p (center J top)) hp

private theorem squared_gap (U V : PTm n) : Γ ⊢[PRAAx]
    num 380*normSq (sub U V)+num 20*normSq V ≐
      num 19*normSq U+normSq (sub (scale (num 20) V) (scale (num 19) U)) := by
  apply deriveNat
  ipra_simps
  simp only [normSq_eval, re_sub, im_sub, re_scale, im_scale]
  ipra_simps
  ring

/-- Every rational orbit point on the selected unit circle is separated
from each normalized query by the same positive rational gap. -/
theorem kernel_gap (ξ z : PTm n) (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one)
    (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20)) :
    Γ ⊢[PRAAx] lower (qsub ξ z) one (num 20) := by
  let E := rawDen ξ*rawDen z
  let U := scale (rawDen z) (rawGaussian ξ)
  let V := scale (rawDen ξ) (rawGaussian z)
  let S := E*E
  let D := normSq (sub U V)
  let T := normSq (sub (scale (num 20) V) (scale (num 19) U))
  have h20 : Γ ⊢[PRAAx] le one (num 20 : PTm n) := Common.one_le_succ (num 19)
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (raw_den_positive ξ) (raw_den_positive z)
  have repU : Γ ⊢[PRAAx] represents ξ U E := represents_rescale _ _ _ _ (raw_represents ξ)
  have repV : Γ ⊢[PRAAx] represents z V E :=
    GaussianRationalSyntheticDivision.rescale_to _ _ _ _ _ (raw_represents z) (mul_comm _ _)
  have square := qnormSq_represents ξ U E hE repU
  have unit := fraction_represents (Γ := Γ) one one (le_refl one)
  have hU : Γ ⊢[PRAAx] normSq U ≐ S :=
    le_antisymm
      (le_congr (one_mul _) (one_mul _) (comparison_to_cleared _ _ (normSq U) one S one square unit
        (rationalLE_congr hξ.eqSymm (.eqRefl _) (reflexive _))))
      (le_congr (Common.mul_one_right _) (Common.mul_one_right _)
        (comparison_to_cleared _ _ one (normSq U) one S unit square
        (rationalLE_congr (.eqRefl _) hξ.eqSymm (reflexive _))))
  have hV := bounded_to_cleared z V E (num 19) (num 20) hE h20 repV hz
  have scaled : Γ ⊢[PRAAx] le (num 380*S+num 8000*normSq V) (num 7600*normSq U) := by
    have h := Common.add_le_add (le_refl (num 380*S)) (mul_le_mul_left (num 20) hV)
    exact le_congr (by dsimp only [S]; ipra_ring)
      ((show Γ ⊢[PRAAx] num 380*S+num 20*(num 19*num 19*(E*E)) ≐ num 7600*S by
          dsimp only [S]; ipra_ring).eqTrans (congrMul (.eqRefl _) hU.eqSymm)) h
  have pad : Γ ⊢[PRAAx] le (num 7600*normSq U) (num 380*(num 400*D)+num 8000*normSq V) :=
    le_congr (.eqRefl _)
      (((congrMul (.eqRefl (num 400)) (squared_gap U V)).eqTrans
        (show Γ ⊢[PRAAx] num 400*(num 19*normSq U+T) ≐ num 7600*normSq U+num 400*T by
          ipra_ring)).eqSymm.eqTrans
        (show Γ ⊢[PRAAx] num 400*(num 380*D+num 20*normSq V) ≐
            num 380*(num 400*D)+num 8000*normSq V by ipra_ring))
      (le_add_right _ _)
  have hD : Γ ⊢[PRAAx] le S (num 400*D) :=
    RationalValueBounds.positive_cancel (Common.one_le_succ (num 379))
      (le_of_add_le_add_right (le_trans scaled pad))
  exact lower_from_representation _ _ _ _ _ hE h20
    (qsub_represents ξ z U V E hE repU repV)
    (le_congr (by dsimp only [S]; ipra_ring) (by dsimp only [D]; ipra_ring) hD)

/-- The complex derivative kernel for the real part of the analytic
disk logarithm, evaluated in selected-circle coordinates. -/
def kernel (ξ z : PTm n) : PTm n :=
  let w := reciprocal (qsub ξ z)
  qmul (qmul (radiusPoint two one) ξ) (qmul w w)

theorem kernel_bound (ξ z : PTm n) (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one)
    (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20)) :
    Γ ⊢[PRAAx] bounded (kernel ξ z) (num 800) one := by
  let w := reciprocal (qsub ξ z)
  have h20 : Γ ⊢[PRAAx] le one (num 20 : PTm n) := Common.one_le_succ (num 19)
  have first := bounded_product (radiusPoint two one) ξ two one one one
    (le_refl one) (le_refl one) (radius_bounded two one (le_refl one)) (unit_bounded ξ hξ)
  have hw : Γ ⊢[PRAAx] bounded w (num 20) one :=
    inverse_bound _ one (num 20) (le_refl one) h20 (kernel_gap ξ z hξ hz)
  have second := bounded_product w w _ _ _ _ (le_refl one) (le_refl one) hw hw
  have both := bounded_product _ _ _ _ _ _
    (positive_product _ _ (le_refl one) (le_refl one))
    (positive_product _ _ (le_refl one) (le_refl one)) first second
  exact bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) both

/-- The derivative kernel bound at either horizontal row of the original
computed mark and its selected radius, on any shared refinement. -/
theorem marked_row_kernel_bound (q J R N a atop abot A j ξ : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le (findMark q J R atop abot) (reportHeightDivisions R))
    (hL : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M)))
    (hj : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] lt j (rowCount (A*meshDenominator N M) (A*leftNumerator N M a)))
    (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    let b := findMark q J R atop abot
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M b
    let V := queryRows J S L (if top then U else zero) (if top then zero else U)
    let z := normalizedQuery J R (if top then atop else abot) (entry V j) top
    Γ ⊢[PRAAx] bounded (kernel ξ z) (num 800) one :=
  kernel_bound _ _ hξ (normalized_query_bound _ _ _ _ top
    (RetainedHorizontalExteriorClearance.marked_row_center_bound q J R N a atop abot A j top
      hA hN hb hL hj))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeKernel
