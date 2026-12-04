import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonPolynomialError
import IPRADerivations.Analysis.Gamma.Zeta.Coefficients.GaussianGammaZetaCoefficientNorm
import IPRADerivations.Analysis.Logarithm.FiniteSeries.Composition.GaussianFiniteLogarithmDyadicTail

/-! # The weighted circle mean of the actual finite factor logarithms -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorPoisson

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianRationalHorner (evaluate qmul subst_qmul positive_product)
open GaussianRationalMetric (bounded subst_bounded distanceBounded qnormSq)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same distance_symmetric)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalCoefficientRecursion (inversePoint)
open GaussianRationalFiniteSum (sum)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open GaussianEuclideanDistanceName (fraction)
open GaussianBalancedRadiusSyntax (unit subst_unit unit_positive)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskPoissonKernelMean (query query_bound circle circle_norm meanDepth meanOrbitPrecision)
open CountedDiskPoissonPolynomialMean
  (weight subst_weight evaluationData evaluationBody evaluation_at polynomialMean subst_evaluationData)
open CountedDiskPoissonPolynomialError (paidMean)
open CountedDiskMercatorSum (slopesBounded subst_slopesBounded seriesSum subst_seriesSum paid_polynomial_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weight_bound (ξ v : PTm n) (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) : Γ ⊢[PRAAx] bounded (weight ξ v) (num 13) one := by
  let u := circle ξ
  let a := CountedDiskPoissonArithmetic.kernel u v
  let A := CountedDiskPoissonArithmetic.kernelNumerator u v
  let D := CountedDiskPoissonArithmetic.kernelDenominator u v
  have h := CountedDiskPoissonArithmetic.rational_kernel_bounds u v (circle_norm ξ hξ) hv
  have pos : Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.sign a :=
    GaussianRationalL1.nonnegative_of_representation a A D h.andE₁
      (GaussianEuclideanDistanceName.fraction_represents A D h.andE₁)
  have canon : Γ ⊢[PRAAx] RationalNormalForm.wellFormed a :=
    RationalNormalForm.normalize_well_formed _ _ h.andE₁
  exact GaussianMonicResidualRadius.bounded_of_l1 _ _
    (RationalArgmin.rationalLE_congr
      (GaussianGammaZetaCoefficientNorm.nonnegative_embed_norm a pos canon).eqSymm (.eqRefl _) h.andE₂)

def longData (S N b Z v : PTm n) : PTm n := pairT (pairT S (pairT N b)) (pairT Z v)

ipra_subst longData

def longBody : PTm 2 :=
  qmul (weight (entry (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1))))
    (seriesSum (fstT (fstT (var 1))) (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1))))
      (entry (fstT (sndT (var 1))) (var 0)))

theorem long_at (S N b Z v i : PTm n) : Γ ⊢[PRAAx]
    inst2 longBody i (longData S N b Z v) ≐ qmul (weight (entry Z i) v) (seriesSum S N b (entry Z i)) := by
  simp only [longBody, inst2, subst_qmul, subst_weight, subst_seriesSum, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := longData S N b Z v
  have l : Γ ⊢[PRAAx] fstT d ≐ pairT S (pairT N b) := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT d ≐ pairT Z v := snd_pair _ _
  have s : Γ ⊢[PRAAx] fstT (fstT d) ≐ S := l.fstE
  have u := l.sndE
  have z : Γ ⊢[PRAAx] entry (fstT (sndT d)) i ≐ entry Z i :=
    entry_congr r.fstE (.eqRefl _)
  change Γ ⊢[PRAAx] qmul (weight (entry (fstT (sndT d)) i) (sndT (sndT d)))
      (seriesSum (fstT (fstT d)) (fstT (sndT (fstT d))) (sndT (sndT (fstT d))) (entry (fstT (sndT d)) i)) ≐ _
  ipra_congr (qmul (weight (var 0) (var 1)) (seriesSum (var 2) (var 3) (var 4) (var 0)) : PTm 5)
    with [z, r.sndE, s, u.fstE, u.sndE]

def longMean (S N b Z v m : PTm n) : PTm n := qmul (inversePoint m) (sum longBody m (longData S N b Z v))

/-- On the very same rational circle, replacing the finite polynomial
values by any longer literal factor sums costs at most thirteen times
the error budget for the unweighted series. -/
theorem long_mean_error (S N D k r a T v : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] slopesBounded S N D)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) : Γ ⊢[PRAAx]
    distanceBounded
      (longMean S N (CountedDiskMercatorSum.degree N D k+r) (samples a T) v (sampleCount a))
      (polynomialMean (CountedDiskMercatorSum.polynomial S N (CountedDiskMercatorSum.degree N D k))
        (samples a T) v (sampleCount a)) (num 13) (unit k) := by
  let d := CountedDiskMercatorSum.degree N D k
  let C := CountedDiskMercatorSum.polynomial S N d
  let Z := samples a T
  let m := sampleCount a
  have rows : Γ ⊢[PRAAx] termsDistance longBody evaluationBody m
      (longData S N (d+r) Z v) (evaluationData C Z v) (num 13) (unit k) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let A := Syn.shift a
    let T' := Syn.shift T
    let B := Syn.shift S
    let j := Syn.shift N
    let E := Syn.shift D
    let K := Syn.shift k
    let R := Syn.shift r
    let V := Syn.shift v
    let i : PTm (n+1) := var 0
    let Z' := samples A T'
    let ξ := entry Z' i
    let e := CountedDiskMercatorSum.degree j E K
    let P := CountedDiskMercatorSum.polynomial B j e
    have range : Δ ⊢[PRAAx] lt i (sampleCount A) := by
      simpa only [Δ, m, i, A, Syn.shift, subst_sampleCount] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have unit : Δ ⊢[PRAAx] qnormSq ξ ≐ fraction one one :=
      (orbit_entry_unit (rotation A T') (sampleCount A) i range (rotation_unit A T')).andE₂
    have hE : Δ ⊢[PRAAx] le one E := by
      simpa only [E, Fm.shift, Syn.shift, subst_le, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        using hD.shift.wk
    have hB : Δ ⊢[PRAAx] slopesBounded B j E := by
      simpa only [B, j, E, Fm.shift, Syn.shift, subst_slopesBounded] using hS.shift.wk
    have hV : Δ ⊢[PRAAx] bounded V (num 12) one := by
      simpa only [V, Fm.shift, Syn.shift, subst_bounded, PTm.subst_num,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hv.shift.wk
    have dist := paid_polynomial_tail B j E K R ξ hE hB (GaussianRationalPowerAlgebra.unit_bounded ξ unit)
    have weighted := distance_mul_left (le_refl one) (unit_positive K) (weight_bound ξ V unit hV) dist
    have read := distance_congr (long_at B j (e+R) Z' V i).eqSymm (evaluation_at P Z' V i).eqSymm
      (Common.mul_one_right _) (one_mul _) weighted
    simpa only [Δ, A, T', B, j, E, K, R, V, i, Z', ξ, e, P, d, C, Z, Syn.shift, subst_longData,
      subst_evaluationData, subst_samples, CountedDiskMercatorSum.subst_degree, CountedDiskMercatorSum.subst_polynomial,
      PTm.subst_add, PTm.subst_num, subst_unit, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using read
  have hm : Γ ⊢[PRAAx] le one m := unit_positive _
  have raw := sum_distance longBody evaluationBody m _ _ _ _ (unit_positive k) rows
  have divided := distance_mul_left hm (unit_positive k) (GaussianRationalDivisionByNatural.inverse_bound m hm) raw
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hm (unit_positive k)) (unit_positive k)
    (le_of_eq_add (d := zero) (by ipra_ring)) divided

/-- The exact rational Poisson mean reproduces every longer finite
Mercator sum at the query, on one common paid circle. -/
theorem paid_mercator_mean (S N D k r v : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] slopesBounded S N D)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    let K := k+num 4
    let d := CountedDiskMercatorSum.degree N D K
    let C := CountedDiskMercatorSum.polynomial S N d
    let p := CountedDiskPoissonPolynomialError.precision C d K
    Γ ⊢[PRAAx] distanceBounded
      (longMean S N (d+r) (samples (meanDepth d p) (meanOrbitPrecision d p)) v (sampleCount (meanDepth d p)))
      (seriesSum S N (d+r) (query v)) one (unit k) := by
  dsimp only
  let K := k+num 4
  let d := CountedDiskMercatorSum.degree N D K
  let C := CountedDiskMercatorSum.polynomial S N d
  let p := CountedDiskPoissonPolynomialError.precision C d K
  have first := long_mean_error S N D K r (meanDepth d p) (meanOrbitPrecision d p) v hD hS hv
  have lengthC : Γ ⊢[PRAAx] length C ≐ succ d :=
    (CountedDiskMercatorSum.polynomial_evaluation (Γ := Γ) S N d (query v)).andE₁
  have middle := CountedDiskPoissonPolynomialError.paid_polynomial_mean C d v K lengthC hv
  have tail := paid_polynomial_tail S N D K r (query v) hD hS (query_bound v hv)
  have bridge : Γ ⊢[PRAAx] distanceBounded _ _ (num 13+one) (unit K) :=
    distance_triangle_same _ (paidMean C d v K) _ _ _ _ (unit_positive K) first middle
  have tally := distance_triangle_same _ (evaluate C (query v)) _ _ _ _ (unit_positive K)
    bridge (distance_symmetric _ _ _ _ (unit_positive K) tail)
  have dyadic : Γ ⊢[PRAAx] unit K ≐ num 16*unit k := by
    dsimp only [K, unit]
    exact (pw_add two k (num 4)).eqTrans
      ((congrMul (.eqRefl _) GaussianFiniteLogarithmDyadicTail.two_four).eqTrans (mul_comm _ _))
  have budget : Γ ⊢[PRAAx] le ((num 13+one+one)*unit k) (one*unit K) := by
    apply le_of_eq_add (d := unit k)
    exact (congrMul (.eqRefl _) dyadic).eqTrans (by ipra_ring)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive K) (unit_positive k) budget tally

/-- Use the actual selected and outside root rows to compute the
shared contraction denominator and the one rational Poisson circle. -/
theorem original_factor_mean (R U k r v : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] CountedDiskMercatorSchedule.outsideRoots U)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    let S := CountedDiskMercatorSchedule.slopes R U
    let N := length R+length U
    let D := CountedDiskMercatorSchedule.denominator U
    let K := k+num 4
    let d := CountedDiskMercatorSum.degree N D K
    let C := CountedDiskMercatorSum.polynomial S N d
    let p := CountedDiskPoissonPolynomialError.precision C d K
    Γ ⊢[PRAAx] distanceBounded
      (longMean S N (d+r) (samples (meanDepth d p) (meanOrbitPrecision d p)) v (sampleCount (meanDepth d p)))
      (seriesSum S N (d+r) (query v)) one (unit k) :=
  paid_mercator_mean _ _ _ k r v (CountedDiskMercatorSchedule.denominator_positive U)
    (CountedDiskMercatorSchedule.slopes_bounded R U hR hU) hv

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorPoisson
