import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinNormalizedQuery
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskChart
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalExteriorClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorDerivativeTail
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRadialStep
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-! Return the reciprocal of a literal omitted pole from the marked-bin
affine logarithm, with its physical radius and deficit sign. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinPoleTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded qsub qnegative subst_qnegative qsub_canonical subst_bounded)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical bounded_product_one_left bound_congr)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower inverse_bound lower_congr)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_commutative)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianReconstructionRoots (difference_chain)
open CountedDiskMercatorNormalization (affine)
open CountedDiskMercatorDerivativeTail (exactFactor)
open CountedDiskMercatorRadialStep (affine_lower)
open RetainedHorizontalCostDiskMask (radiusNumerator radiusDenominator)
open RetainedHorizontalSelectedDiskChart (selectedRadius)
open RetainedCenteredRadiusMark (radiusMarkAt distanceSquareAt radiusSquareAt)
open RetainedLeftBinMask (diskBit)
open RetainedLeftBinLogSlopes
  (slopesAt commonDenominatorAt common_denominator_at_two slopes_at_bounded displacementAt outside_slope_inverse_at)
open RetainedLeftBinNormalizedQuery (normalizedQueryAt query_bound_at)
open RetainedHorizontalExteriorClearance (pole_lower_of_center outside_center_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem radius_numerator_positive (R a : PTm n) : Γ ⊢[PRAAx] le one (radiusNumerator R a) :=
  le_add_left _ _

private theorem radius_denominator_positive (R : PTm n) : Γ ⊢[PRAAx] le one (radiusDenominator R) :=
  positive_product _ _ (Common.one_le_succ (num 319))
    (le_trans Common.one_le_two (le_add_left two (length R)))

/-- Rescale the exact normalized displacement back to the original
physical difference. -/
theorem physical_difference (c R p r : PTm n) :
    let a := radiusMarkAt c R
    let ρ := selectedRadius R a
    Γ ⊢[PRAAx] qmul ρ (qadd (normalizedQueryAt c R p) (displacementAt c R a r)) ≐ qsub p r := by
  let a := radiusMarkAt c R
  let A := radiusNumerator R a
  let B := radiusDenominator R
  let ρ := selectedRadius R a
  let u := radiusPoint B A
  let z := normalizedQueryAt c R p
  let v := displacementAt c R a r
  have inv : Γ ⊢[PRAAx] qmul ρ u ≐ qone :=
    (qmul_commutative ρ u).eqTrans (inverse_radius A B (radius_numerator_positive R a) (radius_denominator_positive R))
  have z' : Γ ⊢[PRAAx] qmul ρ z ≐ qsub p c := qmul_roundtrip ρ u (qsub p c) inv (qsub_canonical p c)
  have v' : Γ ⊢[PRAAx] qmul ρ v ≐ qsub c r := qmul_roundtrip ρ u (qsub c r) inv (qsub_canonical c r)
  exact (qmul_add ρ z v).eqTrans ((qadd_congr z' v').eqTrans (difference_chain p c r))

private theorem slope_read_bound (c R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let D := commonDenominatorAt c R
    Γ ⊢[PRAAx] bounded (entry (slopesAt c R) i) (pred D) D := by
  let S := slopesAt c R
  let D := commonDenominatorAt c R
  have read : Γ ⊢[PRAAx] lt i (length R) ⟶ bounded (entry S i) (pred D) D := by
    simpa only [Fm.subst_imp,subst_lt,subst_bounded,subst_entry,PTm.subst_pred,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift] using (slopes_at_bounded (Γ := Γ) c R).allE i
  exact read.impE hi

/-- A live omitted occurrence gives its original reciprocal after the
one inverse-radius scaling of the affine logarithmic term. -/
theorem outside_reciprocal_at (c R p i H : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hm : Γ ⊢[PRAAx] diskBit R c (radiusMarkAt c R) (entry R i) ≐ zero)
    (hz : Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) one one)
    (hH : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] lower (qsub p (entry R i)) one H) :
    let a := radiusMarkAt c R
    let s := entry (slopesAt c R) i
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] qmul (radiusPoint (radiusDenominator R) (radiusNumerator R a))
      (exactFactor s z) ≐ reciprocal (qsub p (entry R i)) := by
  let r := entry R i
  let a := radiusMarkAt c R
  let A := radiusNumerator R a
  let B := radiusDenominator R
  let ρ := selectedRadius R a
  let u := radiusPoint B A
  let s := entry (slopesAt c R) i
  let z := normalizedQueryAt c R p
  let v := displacementAt c R a r
  let f := affine s z
  let t := reciprocal f
  let w := qsub p r
  let k := qmul u (qmul s t)
  let D := commonDenominatorAt c R
  have rad : Γ ⊢[PRAAx] qmul ρ u ≐ qone :=
    (qmul_commutative ρ u).eqTrans (inverse_radius A B (radius_numerator_positive R a) (radius_denominator_positive R))
  have vs : Γ ⊢[PRAAx] qmul v s ≐ qone := outside_slope_inverse_at c R i hi hm
  have fac : Γ ⊢[PRAAx] qmul (qadd z v) s ≐ f :=
    (qmul_commutative _ _).eqTrans
      ((qmul_add s z v).eqTrans
        ((qadd_congr (.eqRefl _) ((qmul_commutative s v).eqTrans vs)).eqTrans (qadd_commutative _ _)))
  have hD := common_denominator_at_two (Γ := Γ) c R
  have inv : Γ ⊢[PRAAx] qmul f t ≐ qone :=
    reciprocal_identity_of_lower f one D (le_refl one) (le_trans Common.one_le_two hD)
      (affine_lower s z D hD (slope_read_bound c R i hi) hz)
  have affineCancellation : Γ ⊢[PRAAx] qmul (qadd z v) (qmul s t) ≐ qone :=
    (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr fac (.eqRefl _)).eqTrans inv)
  have cancellation : Γ ⊢[PRAAx] qmul w k ≐ qone :=
    (qmul_congr (physical_difference c R p r).eqSymm (.eqRefl _)).eqTrans
      ((qmul_shuffle ρ (qadd z v) u (qmul s t)).eqTrans
        ((qmul_congr rad affineCancellation).eqTrans (qmul_one_right qone qone_canonical)))
  have wi := reciprocal_identity_of_lower w one H (le_refl one) hH hd
  exact (qmul_one_right k (qmul_canonical _ _)).eqSymm.eqTrans
    ((qmul_congr (.eqRefl k) wi.eqSymm).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans
        ((qmul_congr ((qmul_commutative k w).eqTrans cancellation) (.eqRefl _)).eqTrans
          ((qmul_commutative _ _).eqTrans (qmul_one_right _ (reciprocal_canonical w))))))

/-- The deficit derivative has the negative of the same physical
reciprocal, with no change of contour direction or pole code. -/
theorem outside_deficit_reciprocal_at (c R p i H : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hm : Γ ⊢[PRAAx] diskBit R c (radiusMarkAt c R) (entry R i) ≐ zero)
    (hz : Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) one one)
    (hH : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] lower (qsub p (entry R i)) one H) :
    let a := radiusMarkAt c R
    let s := entry (slopesAt c R) i
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] qmul (radiusPoint (radiusDenominator R) (radiusNumerator R a))
      (qnegative (exactFactor s z)) ≐ qnegative (reciprocal (qsub p (entry R i))) := by
  let a := radiusMarkAt c R
  let u := radiusPoint (radiusDenominator R) (radiusNumerator R a)
  let w := qsub p (entry R i)
  let s := entry (slopesAt c R) i
  let z := normalizedQueryAt c R p
  let t := exactFactor s z
  have h := outside_reciprocal_at c R p i H hi hm hz hH hd
  have commute : Γ ⊢[PRAAx] qnegative (qmul t u) ≐ qnegative (reciprocal w) := by
    ipra_congr (qnegative (var 0) : PTm 1) with [(qmul_commutative t u).eqTrans h] using [subst_qnegative]
  exact (qmul_commutative u (qnegative t)).eqTrans
    ((GaussianInverseBinomialRows.negative_product t u).eqSymm.eqTrans commute)

/-- The actual displacement bound and the original omitted bit pay the
physical clearance and the derivative's normalized disk simultaneously. -/
theorem outside_deficit_reciprocal_from_bin_at (c R p i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hm : Γ ⊢[PRAAx] diskBit R c (radiusMarkAt c R) (entry R i) ≐ zero)
    (hp : Γ ⊢[PRAAx] bounded (qsub p c) (num 233) (num 128)) :
    let a := radiusMarkAt c R
    let s := entry (slopesAt c R) i
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] qmul (radiusPoint (radiusDenominator R) (radiusNumerator R a))
      (qnegative (exactFactor s z)) ≐ qnegative (reciprocal (qsub p (entry R i))) := by
  let r := entry R i
  let a := radiusMarkAt c R
  let D := distanceSquareAt c R r
  let S := radiusSquareAt c R a r
  let z := normalizedQueryAt c R p
  have side : Γ ⊢[PRAAx] le S D := by
    refine .orE (lt_or_le D S) ?_ Prf.hyp0
    have hit : lt D S :: Γ ⊢[PRAAx] diskBit R c a r ≐ one :=
      (lt_bit_one_iff D S).iffMpr Prf.hyp0
    exact succ_ne_zero' _ (hit.eqSymm.eqTrans hm.wk)
  have h20 : Γ ⊢[PRAAx] le one (num 20 : PTm n) := Common.one_le_succ (num 19)
  have hz : Γ ⊢[PRAAx] bounded z one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono z (num 19) (num 20) one one h20 (le_refl one)
      (le_of_eq_add (d := one) (by ipra_ring)) (query_bound_at c R p hp)
  have hd := pole_lower_of_center c p r hp (outside_center_lower c R a r side)
  exact outside_deficit_reciprocal_at c R p i (num 10) hi hm hz (Common.one_le_succ (num 9)) hd

/-- Reflected selected terms, as well as omitted terms, have a common
pointwise bound after returning to physical coordinates. -/
theorem physical_factor_bound (c R p i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hz : Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) (num 19) (num 20)) :
    let a := radiusMarkAt c R
    let s := entry (slopesAt c R) i
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint (radiusDenominator R) (radiusNumerator R a)) (exactFactor s z)) (num 20) one := by
  let a := radiusMarkAt c R
  let A := radiusNumerator R a
  let B := radiusDenominator R
  let u := radiusPoint B A
  let s := entry (slopesAt c R) i
  let z := normalizedQueryAt c R p
  let D := commonDenominatorAt c R
  let d : PTm n := num 20
  let f := affine s z
  have hD := le_trans Common.one_le_two (common_denominator_at_two (Γ := Γ) c R)
  have hA := radius_numerator_positive (Γ := Γ) R a
  have hd : Γ ⊢[PRAAx] le one d := Common.one_le_succ (num 19)
  have h2d : Γ ⊢[PRAAx] le two d := le_of_eq_add (d := num 18) (by dsimp only [d]; ipra_ring)
  have smallPred : Γ ⊢[PRAAx] le (pred D) D :=
    le_congr (.eqRefl _) (Common.pos_of_one_le hD).eqSymm (le_succ_self (pred D))
  have hs : Γ ⊢[PRAAx] bounded s one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono s (pred D) D one one hD (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm smallPred) (slope_read_bound c R i hi)
  have hq : Γ ⊢[PRAAx] bounded z (pred d) d := bound_congr (.eqRefl _) (pred_succ (num 19)).eqSymm (.eqRefl _) hz
  have e : Γ ⊢[PRAAx] affine z s ≐ f :=
    qadd_congr (.eqRefl _) (qmul_commutative z s)
  have lowerF : Γ ⊢[PRAAx] lower f one d :=
    lower_congr e (.eqRefl _) (.eqRefl _) (affine_lower z s d h2d hq hs)
  have recip : Γ ⊢[PRAAx] bounded (reciprocal f) d one := inverse_bound f one d (le_refl one) hd lowerF
  have part : Γ ⊢[PRAAx] bounded (exactFactor s z) d one :=
    bound_congr (.eqRefl _) (one_mul d) (.eqRefl _) (bounded_product_one_left (le_refl one) hs recip)
  have ab : Γ ⊢[PRAAx] le B A := by
    apply le_of_eq_add (d := num 295*(length R+two)+a+one)
    dsimp only [A,B,radiusNumerator,radiusDenominator]
    ipra_ring
  have unit : Γ ⊢[PRAAx] bounded u one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono u B A one one hA (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm ab) (radius_bounded B A hA)
  exact bound_congr (.eqRefl _) (one_mul d) (.eqRefl _) (bounded_product_one_left (le_refl one) unit part)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinPoleTransfer
