import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskSplit

/-! The physical chart center and the actual returned factorization
provide the boundary charge for the marked affine logarithm. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskSourceCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical qmul qzero evaluate)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalProductWitness (qnormSq_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalLowerBounds (lower cancel_bounded_product)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalFiniteProduct (product_canonical)
open GaussianEuclideanDistanceName (fraction)
open GaussianBalancedRadiusSyntax (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive)
open RetainedRadiusMark (radiusMark)
open RetainedHorizontalSelectedDiskChart (wideQuery)
open RetainedHorizontalSelectedDiskLogTable (slopes affineProduct)
open RetainedHorizontalSelectedDiskNormalization
  (norm_mul_le centerProduct normalizedProduct center_product_norm center_product_independent boundary_product_norm)
open RetainedHorizontalSelectedDiskSplit (splitLeading split_selected_value split_selected_center)
open RetainedHorizontalChartProduct (splitChart)
open GaussianTaylorSplitCore (status returnedRoots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chargeExponent (M : PTm n) : PTm n := binaryLength (num 8*M)
ipra_subst chargeExponent [GaussianRootSchedule.subst_binaryLength]

/-- A chart center lower bound pays the fixed multiplier of the same
normalized factors at the boundary, independently of the number of roots. -/
theorem affine_bound_of_normalized_values (J R f C M w ξ : PTm n) (top : Bool)
    (hcenter : Γ ⊢[PRAAx] evaluate C qzero ≐ qmul f (normalizedProduct J R qzero top))
    (hboundary : Γ ⊢[PRAAx] evaluate C w ≐ qmul f (normalizedProduct J R ξ top))
    (hc : Γ ⊢[PRAAx] lower (evaluate C qzero) one (num 8))
    (hξ : Γ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one)
    (hm : Γ ⊢[PRAAx] bounded (evaluate C w) M one) :
    Γ ⊢[PRAAx] bounded (affineProduct J R ξ top) (unit (chargeExponent M)) one := by
  let l := centerProduct J R qzero top
  let g := qmul f l
  let A := affineProduct J R ξ top
  let P := normalizedProduct J R ξ top
  let Q := normalizedProduct J R qzero top
  have centerCompare : Γ ⊢[PRAAx] rationalLE (qnormSq (qmul f Q)) (qnormSq g) :=
    norm_mul_le f Q f l (reflexive (qnormSq f)) (center_product_norm J R top)
  have h0 : Γ ⊢[PRAAx] lower (qmul f Q) one (num 8) :=
    GaussianRationalLowerBounds.lower_congr hcenter (.eqRefl _) (.eqRefl _) hc
  have hg : Γ ⊢[PRAAx] lower g one (num 8) := transitive h0 centerCompare
  have onCircle : Γ ⊢[PRAAx] rationalLE (qnormSq (qmul (centerProduct J R ξ top) A)) (qnormSq P) :=
    boundary_product_norm J R ξ top hξ.andE₁ hξ.andE₂
  have align : Γ ⊢[PRAAx] qmul f (qmul (centerProduct J R ξ top) A) ≐ qmul A g :=
    (qmul_congr (.eqRefl _) (qmul_congr (center_product_independent J R ξ top) (.eqRefl A))).eqTrans
      ((qmul_associative f l A).eqSymm.eqTrans (qmul_commutative g A))
  have compare : Γ ⊢[PRAAx] rationalLE (qnormSq (qmul A g)) (qnormSq (evaluate C w)) :=
    rationalLE_congr (qnormSq_congr align) (qnormSq_congr hboundary.eqSymm)
      (norm_mul_le f (qmul (centerProduct J R ξ top) A) f P (reflexive (qnormSq f)) onCircle)
  have hp : Γ ⊢[PRAAx] bounded (qmul A g) M one := transitive compare hm
  have ca : Γ ⊢[PRAAx] canonical A :=
    product_canonical CountedDiskMercatorNormalization.affineBody (length R) (pairT (slopes J R top) ξ)
  have raw : Γ ⊢[PRAAx] bounded A (M*num 8) one :=
    cancel_bounded_product A g M one (num 8) ca (le_refl one) (Common.one_le_succ (num 7)) hg hp
  have growth : Γ ⊢[PRAAx] le (M*num 8) (unit (chargeExponent M)) :=
    le_congr (mul_comm _ _) (.eqRefl _) (binary_length_correct (num 8*M)).andE₁
  exact GaussianCoefficientNameBounds.bounded_radius_mono_one growth raw

/-- Divide out the fixed center multiplier of the actual affine factors.
The original center lower bound prevents loss with the number of roots. -/
theorem affine_bound_at (S B T J M ξ : PTm n) (top : Bool)
    (hs : Γ ⊢[PRAAx] status S B ≐ one)
    (hc : Γ ⊢[PRAAx] lower (evaluate (splitChart S B T J top) qzero) one (num 8))
    (hξ : Γ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one)
    (hm : let R := returnedRoots S B T
      Γ ⊢[PRAAx] bounded (evaluate (splitChart S B T J top) (wideQuery R (radiusMark J R top) ξ)) M one) :
    Γ ⊢[PRAAx] bounded (affineProduct J (returnedRoots S B T) ξ top) (unit (chargeExponent M)) one := by
  exact affine_bound_of_normalized_values J (returnedRoots S B T) (splitLeading S B T J top)
    (splitChart S B T J top) M _ ξ top (split_selected_center S B T J top hs)
    (split_selected_value S B T J ξ top hs) hc hξ hm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskSourceCap
