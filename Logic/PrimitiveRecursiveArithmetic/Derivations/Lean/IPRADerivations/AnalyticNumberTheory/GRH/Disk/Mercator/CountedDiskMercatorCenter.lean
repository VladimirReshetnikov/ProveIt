import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRealMean

/-! # Center evaluation of the actual finite factor sum and Poisson weights -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorCenter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskPoissonKernelMean (query circle circle_norm meanDepth meanOrbitPrecision)
open CountedDiskMercatorPoisson (longData subst_longData longBody)
open CountedDiskMercatorRealMean (realMean real_row original_real_factor_mean)
open CountedDiskMercatorSchedule (slopes denominator outsideRoots)
open GaussianBalancedRadiusSyntax (unit unit_positive)
open RationalValueBounds (radius radius_congr)
open GaussianRationalHorner (qzero qmul qadd positive_product subst_qzero)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_zero_right qzero_add)
open GaussianRationalMetric (bounded qnormSq bounded_zero_norm bounded_of_same_denominator)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open ComplexLogarithmRemainder (normSq normSq_zero normSq_eval)
open CountedDiskPoissonArithmetic (kernel kernelNumerator kernelDenominator circleNumerator queryNumerator)
open CountedDiskMercatorSum (seriesSum seriesBody seriesData series_at subst_seriesSum)
open GaussianFiniteLogarithmPolynomial (value sourceTerm source_term_at subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_bound (A : PTm n) : Γ ⊢[PRAAx] bounded (qzero : PTm n) A one :=
  bounded_of_same_denominator (le_refl one) (GaussianRationalHorner.zero_represents one)
    (le_congr normSq_zero.eqSymm (.eqRefl _) (zero_le _))

/-- The exact rational Poisson multiplier at the center is one on the
same circle, including the actual squared-denominator implementation. -/
theorem center_kernel (u : PTm n) (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one) :
    Γ ⊢[PRAAx] kernel u qzero ≐ fraction one one := by
  let U := circleNumerator u qzero
  let V := queryNumerator u qzero
  let E := rawDen u*rawDen (qzero : PTm n)
  let D := kernelDenominator u qzero
  let A := kernelNumerator u qzero
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (raw_den_positive u) (raw_den_positive qzero)
  have repV : Γ ⊢[PRAAx] GaussianRationalHorner.represents qzero V E :=
    GaussianRationalSyntheticDivision.rescale_to _ _ _ _ _ (raw_represents qzero) (mul_comm _ _)
  have normV : Γ ⊢[PRAAx] normSq V ≐ zero :=
    bounded_zero_norm _ _ E one hE (le_refl one) repV (zero_bound zero)
  have v := GaussianProductNorm.norm_zero_values V normV
  have den : Γ ⊢[PRAAx] D ≐ normSq U := by
    change Γ ⊢[PRAAx] normSq (GaussianRootAlgebra.sub U V) ≐ normSq U
    apply deriveNat
    simp only [normSq_eval, GaussianRootAlgebra.re_sub, GaussianRootAlgebra.im_sub, v.1, v.2,
      _root_.sub_zero]
  have numer : Γ ⊢[PRAAx] A ≐ normSq U :=
    (congrMonus (.eqRefl _) normV).eqTrans (monus_zero _)
  have hD : Γ ⊢[PRAAx] le one D :=
    (CountedDiskPoissonArithmetic.rational_kernel_bounds u qzero hu (zero_bound (num 12))).andE₁
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalNormalForm.normalize_well_formed _ _ hD)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (fraction_represents A D hD) (fraction_represents one one (le_refl one)) hD (le_refl one)
  have e := natEq (numer.eqTrans den.eqSymm)
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  rw [e]
  ring

private theorem mercator_zero (b : PTm n) : Γ ⊢[PRAAx] value b qzero ≐ qzero := by
  have all : Γ ⊢[PRAAx] .all (value (var 0) qzero ≐ qzero) := by
    ipra_qfind [subst_value, subst_qzero]
    · exact GaussianRationalFiniteSum.sum_zero sourceTerm qzero
    · rw [value, value]
      refine (GaussianRationalFiniteSum.sum_succ sourceTerm (var 0) qzero).eqTrans ?_
      rw [source_term_at]
      let i : PTm (n+1) := var 0
      let Δ := (value i qzero ≐ qzero) :: Γ.map Fm.shift
      have pow : Δ ⊢[PRAAx] GaussianRationalReciprocal.power qzero (succ i) ≐ qzero :=
        (GaussianRationalReciprocal.power_succ _ _).eqTrans (qmul_zero_right _)
      have next := (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl (GaussianFiniteLogarithmPolynomial.coefficient i)) pow).eqTrans (qmul_zero_right _)
      exact (GaussianRationalSyntheticDivision.qadd_congr Prf.hyp0 next).eqTrans
        (qzero_add _ (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)))
  simpa only [Fm.subst_eq, subst_value, subst_qzero, Syn.subst_var, Syn.inst_zero] using all.allE b

theorem factor_sum_at_center (S N b : PTm n) : Γ ⊢[PRAAx] seriesSum S N b qzero ≐ qzero := by
  have all : Γ ⊢[PRAAx] .all (seriesSum (Syn.shift S) (var 0) (Syn.shift b) qzero ≐ qzero) := by
    ipra_qfind [subst_seriesSum, subst_qzero]
    · exact GaussianRationalFiniteSum.sum_zero seriesBody (seriesData S b qzero)
    · refine (GaussianRationalFiniteSum.sum_succ seriesBody (var 0) (seriesData (Syn.shift S) (Syn.shift b) qzero)).eqTrans ?_
      let A := Syn.shift S
      let d := Syn.shift b
      let i : PTm (n+1) := var 0
      let Δ := (seriesSum A i d qzero ≐ qzero) :: Γ.map Fm.shift
      have point : Δ ⊢[PRAAx] value d (qmul (entry A i) qzero) ≐ value d qzero := by
        ipra_congr (value (var 0) (var 1) : PTm 2) with [.eqRefl d, qmul_zero_right (entry A i)]
      have row : Δ ⊢[PRAAx] inst2 seriesBody i (seriesData A d qzero) ≐ qzero :=
        (series_at A d qzero i).eqTrans (point.eqTrans (mercator_zero d))
      exact (GaussianRationalSyntheticDivision.qadd_congr Prf.hyp0 row).eqTrans
        (qzero_add _ (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)))
  simpa only [Fm.subst_eq, subst_seriesSum, subst_qzero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using all.allE N

def plainBody : PTm 2 :=
  fstT (seriesSum (fstT (fstT (var 1))) (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1))))
    (entry (fstT (sndT (var 1))) (var 0)))

theorem plain_row (S N b Z v i : PTm n) : Γ ⊢[PRAAx]
    RationalFiniteSum.term plainBody i (longData S N b Z v) ≐ fstT (seriesSum S N b (entry Z i)) := by
  simp only [RationalFiniteSum.term, inst2, plainBody, subst_fstT, subst_sndT, subst_seriesSum, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := longData S N b Z v
  have l : Γ ⊢[PRAAx] fstT d ≐ pairT S (pairT N b) := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT d ≐ pairT Z v := snd_pair _ _
  have z : Γ ⊢[PRAAx] entry (fstT (sndT d)) i ≐ entry Z i := entry_congr r.fstE (.eqRefl _)
  change Γ ⊢[PRAAx] fstT (seriesSum (fstT (fstT d)) (fstT (sndT (fstT d))) (sndT (sndT (fstT d)))
    (entry (fstT (sndT d)) i)) ≐ _
  ipra_congr (fstT (seriesSum (var 0) (var 1) (var 2) (var 3)) : PTm 4)
    with [l.fstE, l.sndE.fstE, l.sndE.sndE, z]

def plainMean (S N b Z m : PTm n) : PTm n :=
  RationalArithmetic.multiply (fraction one m)
    (RationalFiniteSum.sum plainBody m (longData S N b Z qzero))

theorem center_is_plain (S N b a T : PTm n) : Γ ⊢[PRAAx]
    realMean S N b (samples a T) qzero (sampleCount a) ≐ plainMean S N b (samples a T) (sampleCount a) := by
  let X := longData S N b (samples a T) qzero
  let m := sampleCount a
  have rows : Γ ⊢[PRAAx] RationalFiniteSum.termwiseEq (RationalGaussianRealPart.realBody longBody) plainBody m X X := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let A := Syn.shift a
    let P := Syn.shift T
    let B := Syn.shift S
    let j := Syn.shift N
    let d := Syn.shift b
    let Z := samples A P
    let i : PTm (n+1) := var 0
    let ξ := entry Z i
    have range : Δ ⊢[PRAAx] lt i (sampleCount A) := by
      simpa only [Δ, i, m, A, Syn.shift, subst_sampleCount] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have unit : Δ ⊢[PRAAx] qnormSq ξ ≐ fraction one one :=
      (orbit_entry_unit (rotation A P) (sampleCount A) i range (rotation_unit A P)).andE₂
    have canon := (GaussianRationalFiniteSum.sum_canonical (Γ := Δ) seriesBody j (seriesData B d ξ)).andE₂.andE₁
    have read := (real_row (Γ := Δ) B j d Z qzero i).eqTrans
      ((RationalAlgebra.multiply_congr (.eqRefl _) (center_kernel (circle ξ) (circle_norm ξ unit))).eqTrans
        ((RationalSumConstants.multiply_one_right _ canon).eqTrans (plain_row B j d Z qzero i).eqSymm))
    have eq := RationalArgmin.rationalEq_congr read.eqSymm (.eqRefl _)
      (.eqRefl _)
    simpa only [Δ, X, m, A, P, B, j, d, Z, i, Syn.shift, subst_longData, subst_samples, subst_qzero] using eq
  exact RationalAlgebra.multiply_congr (.eqRefl _) (RationalFiniteSum.sum_ext _ _ _ _ _ rows)

/-- The same circle as the paid scalar Poisson theorem has an
unweighted finite factor average within the requested error of zero. -/
theorem plain_center_error (R U k r : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] outsideRoots U) :
    let S := slopes R U
    let N := length R+length U
    let K := k+num 4
    let d := CountedDiskMercatorSum.degree N (denominator U) K
    let C := CountedDiskMercatorSum.polynomial S N d
    let p := CountedDiskPoissonPolynomialError.precision C d K
    Γ ⊢[PRAAx] radius
      (plainMean S N (d+r) (samples (meanDepth d p) (meanOrbitPrecision d p)) (sampleCount (meanDepth d p)))
      (fstT qzero) one (unit k) := by
  dsimp only
  have dist := original_real_factor_mean R U k r qzero hR hU (zero_bound (num 12))
  refine radius_congr (center_is_plain _ _ _ _ _) (congrFst ?_) (.eqRefl _) (.eqRefl _) dist
  let S := slopes R U
  let N := length R+length U
  let b := CountedDiskMercatorSum.degree N (denominator U) (k+num 4)+r
  have atZero : Γ ⊢[PRAAx] query qzero ≐ qzero := qmul_zero_left _
  have changePoint : Γ ⊢[PRAAx] seriesSum S N b (query qzero) ≐ seriesSum S N b qzero := by
    ipra_congr (seriesSum (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl S, .eqRefl N, .eqRefl b, atZero]
  exact changePoint.eqTrans (factor_sum_at_center S N b)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorCenter
