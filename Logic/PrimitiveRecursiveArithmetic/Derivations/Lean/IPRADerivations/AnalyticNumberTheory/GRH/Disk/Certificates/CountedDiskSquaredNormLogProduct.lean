import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorLogStep
import IPRADerivations.Analysis.Euler.PositiveAxis.GaussianEulerPositiveTimePowerProduct
import IPRADerivations.Analysis.Optimization.Convexity.Secants.RationalMultiplicativeConvexity

/-! # The literal positive-rational norm logarithm of a Gaussian product -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskSquaredNormLogProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qmul_represents positive_product scalar_congr)
open GaussianRationalMetric (distanceBounded qnormSq qnormSq_represents)
open GaussianRationalLowerBounds (lower norm_positive product_lower)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open ComplexLogarithmRemainder (normSq normSq_mul)
open CountedDiskMercatorLogStep (normNum normDen norm_den_positive)
open GaussianPositiveRationalLogarithm (logF data source)
open GaussianNameArithmetic (addF addData)
open GaussianNameEquivalence (crossEquivalent cross_trans diagonal_at cross_to_diagonal)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_product_ratio (q r : PTm n) : Γ ⊢[PRAAx]
    normNum (qmul q r)*(normDen q*normDen r) ≐ normDen (qmul q r)*(normNum q*normNum r) := by
  let s := qmul q r
  let a := rawGaussian q
  let b := rawGaussian r
  let C := rawDen q
  let D := rawDen r
  let g := ComplexLogarithmRemainder.mul a b
  let E := C*D
  have hC := raw_den_positive (Γ := Γ) q
  have hD := raw_den_positive (Γ := Γ) r
  have hE := positive_product C D hC hD
  have raw := qnormSq_represents (Γ := Γ) s (rawGaussian s) (rawDen s) (raw_den_positive s) (raw_represents s)
  have product := qnormSq_represents s g E hE (qmul_represents q r a b C D hC hD (raw_represents q) (raw_represents r))
  have enum : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (normSq g)) (ZT.ofNat (normNum q*normNum r)) := by
    have e := natEq (normSq_mul (Γ := Γ) a b)
    apply ZT.derive
    simpa only [ZT.toZ_ofNat, g, a, b, normNum] using e
  have eden : Γ ⊢[PRAAx] E*E ≐ normDen q*normDen r := by unfold E C D normDen; ipra_ring
  have read := RationalMultiplicativeConvexity.natural_representation_cross _ _ _ _ _
    raw (scalar_congr (.eqRefl _) enum eden product)
  exact read.eqTrans (mul_comm _ _)

def logData (q : PTm n) : PTm n := data (normNum q) (normDen q)
ipra_subst logData [normNum, normDen]

/-- The original scalar log of the literal Gaussian squared norm has a
product law with the same original input denominator and numerator codes. -/
theorem log_product (q r A B : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] lower q one A) (hr : Γ ⊢[PRAAx] lower r one B) : Γ ⊢[PRAAx]
    crossEquivalent logF (addF logF logF) (logData (qmul q r)) (addData (logData q) (logData r)) := by
  let s := qmul q r
  let a := normNum q
  let b := normDen q
  let c := normNum r
  let d := normDen r
  have hs := positive_product _ _ hA hB
  have hq' : Γ ⊢[PRAAx] source a b := .andI (norm_positive q one A (le_refl _) hA hq) (norm_den_positive q)
  have hr' : Γ ⊢[PRAAx] source c d := .andI (norm_positive r one B (le_refl _) hB hr) (norm_den_positive r)
  have both : Γ ⊢[PRAAx] source (a*c) (b*d) :=
    .andI (positive_product _ _ hq'.andE₁ hr'.andE₁) (positive_product _ _ hq'.andE₂ hr'.andE₂)
  have normPos : Γ ⊢[PRAAx] le one (normNum s) :=
    norm_positive s (one*one) (A*B) (le_congr (.eqRefl _) (one_mul one).eqSymm (le_refl _)) hs
      (product_lower q r one A one B hA hB hq hr)
  have valid : Γ ⊢[PRAAx] source (normNum s) (normDen s) := .andI normPos (norm_den_positive s)
  exact cross_trans logF logF (addF logF logF) (logData s) (data (a*c) (b*d))
    (addData (logData q) (logData r))
    (GaussianPositiveRationalLogarithmProperness.original_logarithm_proper _ _ _ _ valid both (norm_product_ratio q r))
    (GaussianEulerPositiveTimePowerProduct.logarithm_product a b c d (.andI hq' hr'))


/-- The same-clock original samples obey the product law with the explicit
sum of the named equality and finite addition errors. -/
theorem log_product_sample (p q r A B : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] lower q one A) (hr : Γ ⊢[PRAAx] lower r one B) : Γ ⊢[PRAAx]
    distanceBounded (ap2 logF p (logData (qmul q r)))
      (qadd (ap2 logF p (logData q)) (ap2 logF p (logData r))) (num 5) (unit p) := by
  let x := logData q
  let y := logData r
  let z := logData (qmul q r)
  let f := addF logF logF
  have left := diagonal_at logF f z (addData x y) p
    (cross_to_diagonal logF f z (addData x y) (log_product q r A B hA hB hq hr))
  have hq' : Γ ⊢[PRAAx] source (normNum q) (normDen q) :=
    .andI (norm_positive q one A (le_refl _) hA hq) (norm_den_positive q)
  have hr' : Γ ⊢[PRAAx] source (normNum r) (normDen r) :=
    .andI (norm_positive r one B (le_refl _) hB hr) (norm_den_positive r)
  have right := GaussianNameRingLaws.add_sample_error logF logF x y p
    (GaussianPositiveRationalLogarithm.name_regular _ _ hq') (GaussianPositiveRationalLogarithm.name_regular _ _ hr')
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold GaussianNameRingLaws.three; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) left right)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskSquaredNormLogProduct
