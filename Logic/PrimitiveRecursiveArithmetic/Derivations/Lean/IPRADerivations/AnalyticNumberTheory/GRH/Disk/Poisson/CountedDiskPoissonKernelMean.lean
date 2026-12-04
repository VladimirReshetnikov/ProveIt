import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonFiniteMean
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonNormalization

/-! # The rational Poisson kernel on the actual circle -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonKernelMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul ofGaussian positive_product subst_qmul)
open GaussianRationalMetric (bounded distanceBounded qnormSq subst_bounded)
open GaussianRationalReciprocal (power powerF subst_power bound_congr)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalPowerAlgebra (qmul_commutative unit_power unit_bounded)
open GaussianRationalProductWitness (norm_multiply)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_represents)
open GaussianRationalCoefficientRecursion (inversePoint subst_inversePoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalFiniteSum (sum)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianBalancedRadiusSyntax (unit subst_unit unit_positive)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalGaussianEmbedding (embed subst_embed)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open CountedDiskPoissonArithmetic (kernel kernelNumerator kernelDenominator circleNumerator queryNumerator)
open CountedDiskPoissonNormalization (normalized_fourier_argument actual_kernel_paid_error order)
open CountedDiskPoissonSeries (finiteValue subst_finiteValue)
open CountedDiskPoissonFiniteMean (kernelBody kernel_at finiteMean paid_finite_mean)
open CountedDiskPoissonGeometricError (samples sampleCount precision subst_samples subst_sampleCount)
open CountedDiskPoissonGeometricMean (gridData subst_gridData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def circle (ξ : PTm n) : PTm n := qmul (naturalPoint (num 14)) ξ
def query (v : PTm n) : PTm n := qmul v (inversePoint (num 14))

ipra_subst circle
ipra_subst query

private theorem scalar_norm : Γ ⊢[PRAAx] qnormSq (naturalPoint (num 14) : PTm n) ≐ fraction (num 196) one := by
  let g : PTm n := ComplexLogarithmRemainder.scale (num 14) ComplexLogarithmRemainder.oneCode
  have scaleNorm : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq g ≐ num 196 :=
    (ComplexLogarithmRemainder.normSq_scale _ _).eqTrans
      ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_one).eqTrans (by ipra_ring))
  have rep := GaussianRationalMetric.qnormSq_represents (naturalPoint (num 14)) g one (le_refl one)
    (natural_point_represents (Γ := Γ) (num 14))
  apply RationalFiniteSum.canonical_equal _ _ _ _ (one*one) one
    (GaussianRationalMetric.qnormSq_canonical _) (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    rep (fraction_represents (num 196) one (le_refl one))
    (positive_product _ _ (le_refl _) (le_refl _)) (le_refl _)
  have eq := natEq scaleNorm
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, IPRA.Q.mk_mul, IPRA.Q.mk_one, map_mul, map_one]
  simpa only [_root_.mul_one] using eq

theorem circle_norm (ξ : PTm n) (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] qnormSq (circle ξ) ≐ fraction (num 196) one :=
  (norm_multiply (naturalPoint (num 14)) ξ).eqTrans
    ((RationalAlgebra.multiply_congr scalar_norm hξ).eqTrans
      (RationalSumConstants.multiply_one_right _ (RationalNormalForm.normalize_well_formed _ _ (le_refl one))))

theorem query_bound (v : PTm n) (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] bounded (query v) one one := by
  have h14 : Γ ⊢[PRAAx] le one (num 14) := Common.one_le_succ (num 13)
  have q : Γ ⊢[PRAAx] bounded (query v) (num 12) (num 14) :=
    bound_congr (qmul_commutative (inversePoint (num 14)) v) (.eqRefl _) (Common.mul_one_right _)
      (GaussianRationalDivisionByNatural.division_bound v (num 12) one (num 14) h14 (le_refl one) hv)
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ h14 (le_refl one)
    (le_of_eq_add (d := two) (by ipra_ring)) q

def tailOrder (k : PTm n) : PTm n := pred (order k)

theorem order_succ (k : PTm n) : Γ ⊢[PRAAx] order k ≐ succ (tailOrder k) :=
  Common.pos_of_one_le (positive_product _ _ (Common.one_le_succ (num 4))
    (le_trans (Common.one_le_succ (num 3)) (le_add_left (num 4) k)))

/-- Substitute a radius-fourteen sample made from the exact unit orbit
point in the existing rational kernel error theorem. -/
theorem kernel_row_error (ξ v k : PTm n) (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] distanceBounded
      (finiteValue (qmul (query v) (point ξ)) (succ (tailOrder k)))
      (embed (kernel (circle ξ) v)) one (unit k) := by
  have norm := circle_norm ξ hξ
  have arg : Γ ⊢[PRAAx] CountedDiskPoissonNormalization.normalize (circle ξ) v ≐ qmul (query v) (point ξ) :=
    normalized_fourier_argument (circle ξ) v ξ norm hv hξ (.eqRefl _)
  have read : Γ ⊢[PRAAx] finiteValue (CountedDiskPoissonNormalization.normalize (circle ξ) v) (order k) ≐
      finiteValue (qmul (query v) (point ξ)) (succ (tailOrder k)) := by
    ipra_congr (finiteValue (var 0) (var 1) : PTm 2) with [arg, order_succ k]
  exact distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (actual_kernel_paid_error (circle ξ) v k norm hv)

ipra_subst circleNumerator
ipra_subst queryNumerator
ipra_subst kernelDenominator
ipra_subst kernelNumerator
ipra_subst kernel

def actualBody : PTm 2 :=
  qmul (power (entry (fstT (var 1)) (var 0)) (sndT (sndT (var 1))))
    (embed (kernel (circle (entry (fstT (var 1)) (var 0))) (fstT (sndT (var 1)))))

theorem actual_at (S v e i : PTm n) : Γ ⊢[PRAAx]
    inst2 actualBody i (gridData S v e) ≐
      qmul (power (entry S i) e) (embed (kernel (circle (entry S i)) v)) := by
  simp only [actualBody, gridData, inst2, subst_qmul, subst_power, subst_embed, subst_kernel, subst_circle,
    subst_entry, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let tail := snd_pair (Γ := Γ) S (pairT v e)
  have sample : Γ ⊢[PRAAx] entry (fstT (pairT S (pairT v e))) i ≐ entry S i :=
    LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (fst_pair _ _) (.eqRefl i)
  have k : Γ ⊢[PRAAx] embed (kernel (circle (entry (fstT (pairT S (pairT v e))) i))
      (fstT (sndT (pairT S (pairT v e))))) ≐ embed (kernel (circle (entry S i)) v) := by
    ipra_congr (embed (kernel (circle (var 0)) (var 1)) : PTm 2) with [sample, tail.fstE]
  exact qmul_congr (congrAp2 powerF tail.sndE sample) k

def momentMean (S v m e : PTm n) : PTm n :=
  qmul (inversePoint m) (sum actualBody m (gridData S v e))

ipra_subst momentMean [GaussianRationalFiniteSum.subst_sum]

def actualMean (a T v e : PTm n) : PTm n :=
  momentMean (samples a T) v (sampleCount a) e

private theorem truncation_error (a T v e k : PTm n) (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] distanceBounded (finiteMean a T (query v) e (tailOrder k)) (actualMean a T v e) one (unit k) := by
  let S := samples a T
  let N := sampleCount a
  let M := tailOrder k
  let x := pairT M (gridData S (query v) e)
  let y := gridData S v e
  let D := unit k
  have rows : Γ ⊢[PRAAx] termsDistance kernelBody actualBody N x y one D := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let A := Syn.shift a
    let T' := Syn.shift T
    let V := Syn.shift v
    let E := Syn.shift e
    let K := Syn.shift k
    let L := Syn.shift M
    let S' := samples A T'
    let I : PTm (n+1) := var 0
    let ξ := entry S' I
    have hL : L = tailOrder K := by
      simp [L, M, K, Syn.shift, tailOrder, order, PTm.subst_mul, PTm.subst_add, PTm.subst_num]
    have vBound : Δ ⊢[PRAAx] bounded V (num 12) one := by
      simpa only [V, Fm.shift, Syn.shift, subst_bounded, PTm.subst_num, ConciseIPRA.PTm.subst_zero,
        ConciseIPRA.PTm.subst_succ] using hv.shift.wk
    have range : Δ ⊢[PRAAx] lt I (sampleCount A) := by
      simpa only [Δ, I, A, N, Syn.shift, subst_sampleCount] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt I (Syn.shift N))
    have norm : Δ ⊢[PRAAx] qnormSq ξ ≐ fraction one one :=
      (orbit_entry_unit (rotation A T') (sampleCount A) I range (rotation_unit A T')).andE₂
    have weight : Δ ⊢[PRAAx] bounded (power ξ E) one one :=
      unit_bounded _ (unit_power ξ E norm)
    have err := GaussianRationalRoundedPower.distance_mul_left (le_refl one) (unit_positive K)
      weight (kernel_row_error ξ V K norm vBound)
    have left := kernel_at (Γ := Δ) S' (query V) E L I
    have right := actual_at (Γ := Δ) S' V E I
    have paid := distance_congr left.eqSymm right.eqSymm (one_mul one) (one_mul (unit K)) (hL.symm ▸ err)
    simpa only [Δ, x, y, S, N, A, T', V, E, K, L, S', I, D, Syn.shift, subst_pairT, subst_gridData,
      subst_samples, subst_sampleCount, subst_query, subst_unit, ConciseIPRA.PTm.subst_zero,
      ConciseIPRA.PTm.subst_succ] using paid
  have raw := sum_distance kernelBody actualBody N x y one D (unit_positive k) rows
  have hN : Γ ⊢[PRAAx] le one N := unit_positive _
  have divided := GaussianRationalRoundedPower.distance_mul_left hN (unit_positive k)
    (GaussianRationalDivisionByNatural.inverse_bound N hN) raw
  exact distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ hN (unit_positive k)) (unit_positive k)
    (le_of_eq_add (d := zero) (by ipra_ring)) divided

/-- The actual rational Poisson evaluator reproduces a monomial on
the computed orbit up to twice the requested dyadic error. -/
theorem paid_actual_mean (a v e k : PTm n) (hv : Γ ⊢[PRAAx] bounded v (num 12) one)
    (he : Γ ⊢[PRAAx] lt e (succ (tailOrder k)))
    (hM : Γ ⊢[PRAAx] lt (e+tailOrder k) (sampleCount a)) :
    Γ ⊢[PRAAx] distanceBounded (actualMean a (precision a (succ (tailOrder k)+tailOrder k) k) v e)
      (power (query v) e) two (unit k) := by
  let M := tailOrder k
  let T := precision a (succ M+M) k
  have first := GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (unit_positive k)
    (truncation_error a T v e k hv)
  have second := paid_finite_mean a (query v) e M k (query_bound v hv) he hM
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive k) first second)

/-- The same truncation and orbit are used by every monomial up to the
declared degree bound. The extra truncation allowance pays both the
degree guard and the sum of the two dyadic errors. -/
def meanPrecision (d k : PTm n) : PTm n := succ (k+d)

def meanDepth (d k : PTm n) : PTm n :=
  binaryLength (succ (d+tailOrder (meanPrecision d k)))

def meanOrbitPrecision (d k : PTm n) : PTm n :=
  let r := meanPrecision d k
  let M := tailOrder r
  precision (meanDepth d k) (succ M+M) r

def meanSamples (d k : PTm n) : PTm n :=
  samples (meanDepth d k) (meanOrbitPrecision d k)

def meanCount (d k : PTm n) : PTm n := sampleCount (meanDepth d k)

ipra_subst tailOrder [CountedDiskPoissonNormalization.order]
ipra_subst meanPrecision
ipra_subst meanDepth
ipra_subst meanOrbitPrecision [CountedDiskPoissonGeometricError.precision]
ipra_subst meanSamples
ipra_subst meanCount

def commonMean (v e d k : PTm n) : PTm n :=
  momentMean (meanSamples d k) v (meanCount d k) e

/-- One computed circle supports all degrees in the declared range. -/
theorem common_mean_error (v e d k : PTm n) (hv : Γ ⊢[PRAAx] bounded v (num 12) one)
    (he : Γ ⊢[PRAAx] le e d) :
    Γ ⊢[PRAAx] distanceBounded (commonMean v e d k) (power (query v) e) one (unit k) := by
  let r := meanPrecision d k
  let M := tailOrder r
  let a := meanDepth d k
  have hd : Γ ⊢[PRAAx] lt d r := by
    exact Order.lt_succ_of_le (le_add_left d k)
  have cap : Γ ⊢[PRAAx] le r (order r) := le_trans (le_add_right r (num 4))
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ (num 4))))
  have degree : Γ ⊢[PRAAx] lt e (succ M) :=
    lt_congr (.eqRefl _) (order_succ r) (lt_of_le_of_lt he (lt_of_lt_of_le hd cap))
  have enough : Γ ⊢[PRAAx] le (succ (d+M)) (unit a) := (binary_length_correct (succ (d+M))).andE₁
  have count : Γ ⊢[PRAAx] le (unit a) (sampleCount a) :=
    pw_le_pw_exp (Common.one_le_succ one) (le_succ_self a)
  have freq : Γ ⊢[PRAAx] lt (e+M) (sampleCount a) :=
    lt_of_le_of_lt (add_le_add_right M he) (le_trans enough count)
  have kr : Γ ⊢[PRAAx] le (succ k) r := le_congr (succ_eq_add_one k).eqSymm
    (succ_eq_add_one (k+d)).eqSymm (add_le_add_right one (le_add_right k d))
  have paid : Γ ⊢[PRAAx] le (two*unit k) (one*unit r) :=
    le_congr ((pw_succ two k).eqTrans (mul_comm _ _)) (one_mul _).eqSymm
      (pw_le_pw_exp (Common.one_le_succ one) kr)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive r) (unit_positive k) paid
    (paid_actual_mean a v e r hv degree freq)

theorem actual_common_mean_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    ((bounded (var 3) (num 12) one ⋏ le (var 2) (var 1)) ⟶
      distanceBounded (commonMean (var 3) (var 2) (var 1) (var 0))
        (power (query (var 3)) (var 2)) one (unit (var 0))) :=
  closeUniv 4 (.impI (common_mean_error _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonKernelMean
