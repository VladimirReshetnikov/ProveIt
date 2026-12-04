import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorPoisson
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedPositiveExponentialOrder
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! # The scalar Poisson mean of the real parts of the finite factor sums -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorRealMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul ofGaussian_canonical ofGaussian_represents canonical_unique)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalCoefficientRecursion (inversePoint)
open GaussianRationalMetric (bounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianBalancedRadiusSyntax (unit unit_positive)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalGaussianEmbedding (embed embed_from_representation)
open RationalGaussianRealPart (realBody real_product real_sum)
open RationalValueBounds (radius radius_congr)
open CountedDiskPoissonKernelMean (circle query meanDepth meanOrbitPrecision)
open CountedDiskPoissonGeometricError (samples sampleCount)
open CountedDiskPoissonArithmetic (kernel)
open CountedDiskMercatorPoisson (longBody longData longMean long_at original_factor_mean)
open CountedDiskMercatorSum (seriesSum)
open CountedDiskMercatorSchedule (slopes denominator denominator_positive outsideRoots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realMean (S N b Z v m : PTm n) : PTm n :=
  RationalArithmetic.multiply (fraction one m)
    (RationalFiniteSum.sum (realBody longBody) m (longData S N b Z v))

/-- Each term of the actual real fold multiplies the literal real part
of the complex finite factor sum by the original rational kernel. -/
theorem real_row (S N b Z v i : PTm n) : Γ ⊢[PRAAx]
    RationalFiniteSum.term (realBody longBody) i (longData S N b Z v) ≐
      RationalArithmetic.multiply (fstT (seriesSum S N b (entry Z i))) (kernel (circle (entry Z i)) v) := by
  simp only [RationalFiniteSum.term, realBody, inst2, subst_fstT]
  have e := (long_at (Γ := Γ) S N b Z v i).eqTrans (qmul_commutative _ _)
  exact (congrFst e).eqTrans (real_product _ _)

private theorem inverse_embed (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] inversePoint m ≐ embed (fraction one m) := by
  apply canonical_unique _ _ ComplexLogarithmRemainder.oneCode m
    (ofGaussian_canonical _ _ hm) (RationalGaussianEmbedding.embed_canonical _) hm
    (ofGaussian_represents _ _ hm)
  exact embed_from_representation _ _ _ (fraction_represents one m hm)

theorem read_real_average (body : PTm 2) (m x : PTm n) (hm : Γ ⊢[PRAAx] le one m) : Γ ⊢[PRAAx]
    fstT (qmul (inversePoint m) (sum body m x)) ≐
      RationalArithmetic.multiply (fraction one m) (RationalFiniteSum.sum (realBody body) m x) := by
  let Q := sum body m x
  have e := (qmul_commutative (Γ := Γ) (inversePoint m) Q).eqTrans
    (qmul_congr (.eqRefl Q) (inverse_embed m hm))
  exact (congrFst e).eqTrans ((real_product Q (fraction one m)).eqTrans
    ((RationalAlgebra.multiply_congr (real_sum _ _ _) (.eqRefl _)).eqTrans
      (RationalAlgebra.multiply_commutative _ _)))

theorem read_real_mean (S N b Z v m : PTm n) (hm : Γ ⊢[PRAAx] le one m) : Γ ⊢[PRAAx]
    fstT (longMean S N b Z v m) ≐ realMean S N b Z v m :=
  read_real_average longBody m (longData S N b Z v) hm

/-- The finite scalar weighted average and the real part at the
original query have the same paid dyadic error as the complex mean. -/
theorem original_real_factor_mean (R U k r v : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] outsideRoots U) (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    let S := slopes R U
    let N := length R+length U
    let K := k+num 4
    let d := CountedDiskMercatorSum.degree N (denominator U) K
    let C := CountedDiskMercatorSum.polynomial S N d
    let p := CountedDiskPoissonPolynomialError.precision C d K
    Γ ⊢[PRAAx] radius
      (realMean S N (d+r) (samples (meanDepth d p) (meanOrbitPrecision d p)) v (sampleCount (meanDepth d p)))
      (fstT (seriesSum S N (d+r) (query v))) one (unit k) := by
  dsimp only
  have dist := original_factor_mean R U k r v hR hU hv
  have real := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ (unit_positive k) dist
  exact radius_congr (read_real_mean _ _ _ _ _ _ (unit_positive _)) (.eqRefl _) (.eqRefl _) (.eqRefl _) real

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorRealMean
