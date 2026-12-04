import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRealMean

/-! # Total mass of the actual scalar Poisson kernel on the paid circle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonMass

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalMetric (bounded qnormSq subst_bounded)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianRationalReciprocal (power_zero)
open GaussianBalancedRadiusSyntax (unit unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open CountedDiskPoissonGeometricMean (gridData subst_gridData)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskPoissonKernelMean
  (circle circle_norm subst_circle subst_kernel actualBody actual_at momentMean meanDepth meanOrbitPrecision)
open CountedDiskPoissonArithmetic (kernel kernelNumerator kernelDenominator rational_kernel_bounds)
open CountedDiskMercatorRealMean (read_real_average)
open RationalGaussianRealPart (realBody real_product)
open RationalGaussianEmbedding (embed)
open RationalAlgebra (multiply_congr)
open RationalValueBounds (radius radius_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernelData (Z v : PTm n) : PTm n := pairT Z v

ipra_subst kernelData

def kernelBody : PTm 2 := kernel (circle (entry (fstT (var 1)) (var 0))) (sndT (var 1))

theorem kernel_at (Z v i : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.term kernelBody i (kernelData Z v) ≐ kernel (circle (entry Z i)) v := by
  simp only [RationalFiniteSum.term, inst2, kernelBody, subst_kernel, subst_circle, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold kernelData
  ipra_congr (kernel (circle (var 0)) (var 1) : PTm 2)
    with [entry_congr (fst_pair _ _) (.eqRefl _), snd_pair _ _]

def mass (Z v m : PTm n) : PTm n :=
  RationalArithmetic.multiply (fraction one m) (RationalFiniteSum.sum kernelBody m (kernelData Z v))

private theorem real_one : Γ ⊢[PRAAx] fstT (qone : PTm n) ≐ fraction one one := by
  change Γ ⊢[PRAAx] fstT (GaussianRationalHorner.ofGaussian ComplexLogarithmRemainder.oneCode one) ≐ fraction one one
  refine (fst_pair _ _).eqTrans ?_
  have h : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl one
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalNormalForm.normalize_well_formed _ _ h) (RationalNormalForm.normalize_well_formed _ _ h)
    (RationalIntegerNormalization.normalize_preserves_value _ _ h) (GaussianEuclideanDistanceName.fraction_represents _ _ h)
    h h
  apply ZT.derive
  simp only [ZT.toZ_mul, ComplexLogarithmRemainder.oneCode, ComplexLogarithmRemainder.eval_re_code]

private theorem zero_weight_at (Z v i : PTm n) (hd : Γ ⊢[PRAAx] le one (kernelDenominator (circle (entry Z i)) v)) :
    Γ ⊢[PRAAx] RationalFiniteSum.term (realBody actualBody) i (gridData Z v zero) ≐
      kernel (circle (entry Z i)) v := by
  let w := kernel (circle (entry Z i)) v
  have value := (actual_at (Γ := Γ) Z v zero i).eqTrans (qmul_congr (power_zero _) (.eqRefl (embed w)))
  have hc : Γ ⊢[PRAAx] RationalNormalForm.wellFormed w := RationalNormalForm.normalize_well_formed _ _ hd
  simp only [RationalFiniteSum.term, realBody, inst2, subst_fstT]
  exact (congrFst value).eqTrans ((real_product qone w).eqTrans
    ((multiply_congr real_one (.eqRefl w)).eqTrans
      ((RationalAlgebra.multiply_commutative _ _).eqTrans (RationalSumConstants.multiply_one_right w hc))))

/-- The original zero-th moment is exactly the scalar mean of the
original kernel weights, in the same orbit and normalization. -/
theorem read_mass (a T v : PTm n) (hv : Γ ⊢[PRAAx] bounded v (num 12) one) : Γ ⊢[PRAAx]
    fstT (momentMean (samples a T) v (sampleCount a) zero) ≐ mass (samples a T) v (sampleCount a) := by
  let Z := samples a T
  let m := sampleCount a
  have rows : Γ ⊢[PRAAx] RationalFiniteSum.termwiseEq (realBody actualBody) kernelBody m
      (gridData Z v zero) (kernelData Z v) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let A := Syn.shift a
    let P := Syn.shift T
    let V := Syn.shift v
    let i : PTm (n+1) := var 0
    let Z' := samples A P
    let ξ := entry Z' i
    have slot : Δ ⊢[PRAAx] lt i (sampleCount A) := by
      simpa only [Δ, i, m, A, Syn.shift, subst_sampleCount] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have unit : Δ ⊢[PRAAx] qnormSq ξ ≐ fraction one one :=
      (orbit_entry_unit (rotation A P) (sampleCount A) i slot (rotation_unit A P)).andE₂
    have hV : Δ ⊢[PRAAx] bounded V (num 12) one := by
      simpa only [V, Fm.shift, Syn.shift, subst_bounded, PTm.subst_num,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hv.shift.wk
    have hd := (rational_kernel_bounds (circle ξ) V (circle_norm ξ unit) hV).andE₁
    have e := (zero_weight_at Z' V i hd).eqTrans (kernel_at Z' V i).eqSymm
    have row := RationalArgmin.rationalEq_congr e.eqSymm (.eqRefl _) (.eqRefl _)
    simpa only [Δ, Z, m, A, P, V, i, Z', Syn.shift, subst_samples, subst_gridData, subst_kernelData,
      ConciseIPRA.PTm.subst_zero] using row
  exact (read_real_average actualBody m (gridData Z v zero) (unit_positive _)).eqTrans
    (multiply_congr (.eqRefl _) (RationalFiniteSum.sum_ext _ _ _ _ _ rows))

/-- The same literal orbit as the finite polynomial evaluation has
scalar Poisson mass one, up to the requested dyadic error. -/
theorem mass_error (d p v : PTm n) (hv : Γ ⊢[PRAAx] bounded v (num 12) one) : Γ ⊢[PRAAx]
    radius (mass (samples (meanDepth d p) (meanOrbitPrecision d p)) v (sampleCount (meanDepth d p)))
      (fraction one one) one (unit p) := by
  have source := CountedDiskPoissonKernelMean.common_mean_error v zero d p hv (zero_le d)
  have scalar := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ (unit_positive p) source
  exact radius_congr (read_mass (meanDepth d p) (meanOrbitPrecision d p) v hv)
    ((congrFst (power_zero (CountedDiskPoissonKernelMean.query v))).eqTrans real_one) (.eqRefl _) (.eqRefl _) scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonMass
