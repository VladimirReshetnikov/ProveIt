import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftExactLogCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinReflectedBound
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorDerivativeCap
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorDeficitDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskSourceCap
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskScorerCap

/-! Recover the source remainder's 400-unit bound on the literal physical
left query by paying the original finite deficit and its derivative tail. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftExactLogRemainder

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianBalancedRadiusSyntax (unit)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_same)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono norm_from_distance_same)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open RationalArithmetic (add)
open RationalArgmin (rationalLE rationalLE_congr)
open GaussianRationalSyntheticBounds (add_monotone)
open CountedDiskAffineLogHarnack (logStage)
open CountedDiskAffineNormMargin (circularCap fraction_order log_precision_later log_stage_later
  observationClock subst_circularCap)
open CountedDiskDyadicLog (same_fraction_add)
open CountedDiskMercatorDeficit (deficit degree charge)
open CountedDiskMercatorDeficitDerivative (paid_signed_deficit_tail)
open CountedDiskMercatorDerivativeCap (affineCircleCap derivative_cap_sharp)
open CountedDiskMercatorDerivativeTail (exactSum)
open RetainedCenteredRadiusMark (radiusMarkAt)
open RetainedHorizontalCostDiskMask (radiusNumerator radiusDenominator)
open RetainedHorizontalLogDerivativePolynomial (derivative reserve)
open RetainedHorizontalReportCharge (chargeArgument denominator upperNumerator subst_chargeArgument)
open RetainedHorizontalSelectedDiskScorerCap (scorerCap)
open RetainedHorizontalSelectedDiskSourceCap (chargeExponent)
open RetainedLeftBinAffineRowSplit (inverseRadiusAt)
open RetainedLeftBinLogSlopes (slopesAt commonDenominatorAt common_denominator_at_two slopes_at_bounded)
open RetainedLeftBinMask (mask data)
open RetainedLeftBinDiskCount (binCount)
open RetainedLeftBinReflectedBound (exterior_row_bound_sharp)
open RetainedLeftMaskedPoleFold (maskedWeightedRow complement)
open RetainedLeftBinNormalizedQuery (normalizedQueryAt query_bound_at)
open RetainedLeftBinPoleTransfer (sharp_query_bound)
open RetainedLeftExactLogCharge (source_circular_charge_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem inverse_radius_cap (c R : PTm n) :
    Γ ⊢[PRAAx] bounded (inverseRadiusAt c R) (num 64) (num 123) := by
  let a := radiusMarkAt c R
  let A := radiusNumerator R a
  let B := radiusDenominator R
  have hA : Γ ⊢[PRAAx] le one A := le_add_left _ _
  have fit : Γ ⊢[PRAAx] le (B*num 123) (num 64*A) := by
    apply le_of_eq_add (d := num 64*(a+one))
    dsimp only [A,B,radiusNumerator,radiusDenominator]
    ipra_ring
  exact bounded_radius_mono _ B A (num 64) (num 123) hA
    (Common.one_le_succ (num 122)) fit (radius_bounded B A hA)

/-- The signed physical logarithmic derivative of the actual computed
affine disk factors costs at most 400 times the original rounded charge. -/
theorem physical_affine_remainder_bound (q t c R w : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] bounded (qsub w c) (num 233) (num 128))
    (hcap : Γ ⊢[PRAAx] affineCircleCap (slopesAt c R) (length R) (chargeExponent (scorerCap q t))) :
    let P : PTm n := num 16
    let V := succ (quo (P*upperNumerator q t P) (denominator q t P))
    let F := qnegative (exactSum (slopesAt c R) (length R) (normalizedQueryAt c R w))
    Γ ⊢[PRAAx] bounded (qmul (inverseRadiusAt c R) F) (num 400*V) P := by
  intro P V F
  let B := chargeExponent (scorerCap q t)
  let X := chargeArgument q t
  let S := slopesAt c R
  let N := length R
  let D := commonDenominatorAt c R
  let p := logStage N D (observationClock B)
  let d := degree N D B
  let k : PTm n := num 16
  let e : PTm n := num 65536
  let A := num 4352*V+num 1042
  let z := normalizedQueryAt c R w
  have bRead : Γ ⊢[PRAAx] B ≐ binaryLength X := by
    change Γ ⊢[PRAAx] binaryLength (num 8*scorerCap q t) ≐ binaryLength X
    ipra_congr (binaryLength (var 0) : PTm 1)
      with [by dsimp only [X,scorerCap,chargeArgument]; ipra_ring] using [subst_binaryLength]
  have clockFit : Γ ⊢[PRAAx] le (num 512*succ (binaryLength X)) p :=
    le_congr (congrMul (.eqRefl _) (congrSucc bRead)) (.eqRefl _)
      (le_trans (log_precision_later N (observationClock B)) (log_stage_later N D (observationClock B)))
  have chargeCap := source_circular_charge_bound q t p hq clockFit
  have chargeRead : Γ ⊢[PRAAx] charge N D B ≐ circularCap p (binaryLength X) := by
    change Γ ⊢[PRAAx] circularCap p B ≐ circularCap p (binaryLength X)
    ipra_congr (circularCap (var 0) (var 1) : PTm 2) with [.eqRefl p,bRead] using [subst_circularCap]
  have cap : Γ ⊢[PRAAx] rationalLE (charge N D B) (fraction (num 4352*V+num 1041) e) :=
    rationalLE_congr chargeRead.eqSymm (.eqRefl _) chargeCap.andE₂
  have he : Γ ⊢[PRAAx] le one e := Common.one_le_succ (num 65535)
  have hex : Γ ⊢[PRAAx] unit k ≐ e := pw_numeral 2 16
  have hpay : Γ ⊢[PRAAx] le e (unit k) := le_congr (.eqRefl _) hex.eqSymm (le_refl e)
  let h := reserve d (succ k)
  have hu := GaussianBalancedRadiusSyntax.unit_positive (Γ := Γ) h
  have hClock : Γ ⊢[PRAAx] le e (unit h) :=
    le_trans hpay (pw_le_pw_exp Common.one_le_two (le_trans (le_succ_self k) (le_add_right _ _)))
  have error : Γ ⊢[PRAAx] rationalLE (fraction one (unit h)) (fraction one e) :=
    fraction_order one one (unit h) e hu he (le_congr (one_mul _).eqSymm (one_mul _).eqSymm hClock)
  have value : Γ ⊢[PRAAx] add (fraction (num 4352*V+num 1041) e) (fraction one e) ≐ fraction A e :=
    (same_fraction_add _ _ _ he).eqTrans (RationalNonnegativePowers.fraction_congr
      (by dsimp only [A]; ipra_ring) (.eqRefl _))
  have paid : Γ ⊢[PRAAx] rationalLE (add (charge N D B) (fraction one (unit h))) (fraction A e) :=
    rationalLE_congr (.eqRefl _) value (add_monotone _ _ _ _ cap error)
  have hD : Γ ⊢[PRAAx] le two D := common_denominator_at_two c R
  have normal := derivative_cap_sharp S N D B z k A e hD he hpay (slopes_at_bounded c R) hcap
    (sharp_query_bound c R w hp) paid
  let f := derivative (deficit S N D B) d z
  have tail : Γ ⊢[PRAAx] distanceBounded f F one one :=
    paid_signed_deficit_tail S N D B z (le_trans Common.one_le_two hD) (slopes_at_bounded c R)
      (query_bound_at c R w hp)
  have same := distance_symmetric f F e e he
    (distance_radius_mono f F one one e e (le_refl one) he (le_of_eq_add (d := zero) (by ipra_ring)) tail)
  have norm : Γ ⊢[PRAAx] bounded F (e+(one+num 722*A)) e := norm_from_distance_same he same normal
  let Z := qmul (inverseRadiusAt c R) F
  have gain := bounded_product (inverseRadiusAt c R) F (num 64) (num 123) (e+(one+num 722*A)) e
    (Common.one_le_succ (num 122)) he (inverse_radius_cap c R) norm
  have offset : Γ ⊢[PRAAx] le (num 817861) (num 6656*V) :=
    le_trans (le_of_eq_add (d := num 34107) (by ipra_ring))
      (mul_le_mul_left (num 6656) chargeCap.andE₁)
  have fit : Γ ⊢[PRAAx] le (e+(one+num 722*A)) (num 3148800*V) :=
    le_congr (by dsimp only [e,A]; ipra_ring) (by ipra_ring) (add_le_add_left (num 3142144*V) offset)
  exact bounded_radius_mono Z _ _ (num 400*V) P
    (GaussianRationalHorner.positive_product _ _ (Common.one_le_succ (num 122)) he)
    (Common.one_le_succ (num 15))
    (le_congr (by dsimp only [P]; ipra_ring) (by dsimp only [e]; ipra_ring)
      (mul_le_mul_left (num 1024) fit)) gain

/-- The original omitted pole row costs 850 times the same report
charge. This uses the exact native count of the selected bin and the
literal kernel weight on the refined grid. -/
theorem exterior_row_bound_850 (q t c R V T j K E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hE : Γ ⊢[PRAAx] le one E)
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V j) c) (num 233) (num 128))
    (hw : Γ ⊢[PRAAx] bounded (entry T j) K E)
    (hcap : Γ ⊢[PRAAx] affineCircleCap (slopesAt c R) (length R) (chargeExponent (scorerCap q t)))
    (hCount : let P : PTm n := num 16
      let W := succ (quo (P*upperNumerator q t P) (denominator q t P))
      Γ ⊢[PRAAx] le (P*binCount mask R (data R c (radiusMarkAt c R))) (num 45*W)) :
    let P : PTm n := num 16
    let W := succ (quo (P*upperNumerator q t P) (denominator q t P))
    let m := data R c (radiusMarkAt c R)
    Γ ⊢[PRAAx] bounded (maskedWeightedRow (complement mask) R V T j m) (K*(num 850*W)) (P*E) := by
  intro P W m
  let B := binCount mask R m
  let Remainder := qmul (inverseRadiusAt c R)
    (qnegative (exactSum (slopesAt c R) (length R) (normalizedQueryAt c R (entry V j))))
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have den := positive_product _ _ hP hE
  have weight : Γ ⊢[PRAAx] bounded (entry T j) (P*K) (P*E) :=
    bounded_radius_mono _ K E (P*K) (P*E) hE den (le_of_eq_add (d := zero) (by ipra_ring)) hw
  have core : Γ ⊢[PRAAx] bounded Remainder (num 400*W) P :=
    physical_affine_remainder_bound q t c R (entry V j) hq hp hcap
  have weighted : Γ ⊢[PRAAx] bounded (qmul (entry T j) Remainder) (K*(num 400*W)) (P*E) :=
    bound_congr (.eqRefl _) (.eqRefl _) (mul_comm _ _)
      (bounded_product _ _ K E (num 400*W) P hE hP hw core)
  have exactRow := exterior_row_bound_sharp c R V T j (P*K) (K*(num 400*W)) (P*E) den hp weight weighted
  have count : Γ ⊢[PRAAx] le (P*B) (num 45*W) := hCount
  have rest : Γ ⊢[PRAAx] le (K*(num 400*W)+(num 10*(P*K))*B) (K*(num 850*W)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add_left (K*(num 400*W)) (mul_le_mul_left (num 10*K) count))
  exact bounded_radius_mono_same den rest exactRow

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftExactLogRemainder
