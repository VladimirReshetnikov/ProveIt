import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonPositiveData
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusFiniteSum

/-! Positive boundary data dominate the derivative-kernel fold on the counted orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianPositiveRealArithmetic (sign natural_representation)
open GaussianPositiveRadiusFiniteSum (boundBy bound_congr rowBounds multiply_bound
  from_embedded_representation sum_bound)
open RationalArgmin (denominator_positive)
open RationalGaussianEmbedding (embed subst_embed)
open CountedDiskPoissonPositiveData (nonnegativeRows subst_nonnegativeRows)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open RetainedHorizontalLogDerivativeKernel (kernel kernel_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_kernel {m : ℕ} (σ : Fin n → PTm m) (ξ z : PTm n) :
    Syn.subst σ (kernel ξ z) = kernel (Syn.subst σ ξ) (Syn.subst σ z) := by
  simp [kernel, GaussianDominantPairAlgebra.subst_radiusPoint,
    GaussianRationalReciprocal.subst_reciprocal, two, one]

def weightBody : PTm 2 := embed (entry (var 1) (var 0))
def weightedData (S X z : PTm n) : PTm n := pairT S (pairT X z)
ipra_subst weightedData

def weightedBody : PTm 2 :=
  qmul (kernel (entry (fstT (var 1)) (var 0)) (sndT (sndT (var 1))))
    (embed (entry (fstT (sndT (var 1))) (var 0)))

private theorem weighted_at (S X z i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedBody i (weightedData S X z) ≐
      qmul (kernel (entry S i) z) (embed (entry X i)) := by
  simp only [inst2, weightedBody, weightedData, subst_qmul, subst_kernel, subst_entry,
    subst_embed, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) S (pairT X z)
  apply GaussianRationalSyntheticDivision.qmul_congr
  · ipra_congr (kernel (var 0) (var 1) : PTm 2)
      with [entry_congr (fst_pair _ _) (.eqRefl i), tail.sndE] using [subst_kernel]
  · ipra_congr (embed (var 0) : PTm 1) with [entry_congr tail.fstE (.eqRefl i)]

private theorem embedded_own_bound (r : PTm n) (hr : Γ ⊢[PRAAx] sign r) :
    Γ ⊢[PRAAx] boundBy (embed r) (embed r) := by
  let A := GaussianPositiveRealArithmetic.numerator r
  let D := RationalSupMetric.denominatorOf r
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive r
  have rep := natural_representation r hr
  apply from_embedded_representation _ _ A D hD rep
  apply GaussianRationalMetric.bounded_of_cleared _ _ _ _ _ hD hD
    (RationalGaussianEmbedding.embed_from_representation _ _ _ rep)
  exact le_congr
    ((congrMul (.eqRefl _) (GaussianDominantPairAlgebra.radius_numerator_norm A)).eqTrans
      (mul_comm _ _)).eqSymm (.eqRefl _) (le_refl _)

/-- Norm domination of the actual complex kernel fold by 800 times
the unweighted mass on the same rational unit orbit. -/
theorem weighted_sum_bound (a T X z : PTm n) (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20))
    (hX : Γ ⊢[PRAAx] nonnegativeRows X (sampleCount a)) :
    let S := samples a T
    let N := sampleCount a
    let C : PTm n := embed (fraction (num 800) one)
    Γ ⊢[PRAAx] boundBy (sum weightedBody N (weightedData S X z)) (qmul C (sum weightBody N X)) := by
  let S := samples a T
  let N := sampleCount a
  let C : PTm n := embed (fraction (num 800) one)
  have rows : Γ ⊢[PRAAx] rowBounds weightedBody (multiplyBody weightBody) N
      (weightedData S X z) (pairT C X) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let A := Syn.shift a
    let B := Syn.shift T
    let V := Syn.shift z
    let X' := Syn.shift X
    let c : PTm (n+1) := embed (fraction (num 800) one)
    let ξ := entry (samples A B) i
    let x := entry X' i
    have range : Δ ⊢[PRAAx] lt i (sampleCount A) := by
      simpa only [Δ, i, A, N, Syn.shift, subst_sampleCount] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift N))
    have vz : Δ ⊢[PRAAx] bounded V (num 19) (num 20) := by
      simpa only [V, Fm.shift, Syn.shift, subst_bounded, PTm.subst_num,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hz.shift.wk
    have shifted : Γ.map Fm.shift ⊢[PRAAx] nonnegativeRows X' (Syn.shift N) := by
      simpa only [X', Fm.shift, Syn.shift, subst_nonnegativeRows] using hX.shift
    have rules : Δ ⊢[PRAAx] lt i (Syn.shift N) ⟶ sign x := by
      simpa only [nonnegativeRows, sign, Fm.subst_imp, subst_lt, subst_le, RationalSupMetric.numeratorOf,
        subst_entry, subst_fstT, subst_sndT, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, x] using
        (shifted.allE i).wk
    have pos : Δ ⊢[PRAAx] sign x := .impE rules Prf.hyp0
    have unit := (orbit_entry_unit (rotation A B) (sampleCount A) i range (rotation_unit A B)).andE₂
    have hk : Δ ⊢[PRAAx] boundBy (kernel ξ V) c :=
      from_embedded_representation _ _ (num 800) one (le_refl one)
        (fraction_represents _ _ (le_refl one)) (kernel_bound ξ V unit vz)
    have right : Δ ⊢[PRAAx] inst2 (multiplyBody weightBody) i (pairT c X') ≐ qmul c (embed x) := by
      have read : inst2 weightBody i X' = embed x := by simp [weightBody, inst2, x]
      simpa only [read] using multiply_body_at (Γ := Δ) weightBody c i X'
    have row := bound_congr (weighted_at (samples A B) X' V i).eqSymm right.eqSymm
      (multiply_bound _ _ _ _ hk (embedded_own_bound x pos))
    simpa only [Δ, i, A, B, V, X', S, N, C, c, Syn.shift, subst_weightedData, subst_sampleCount,
      subst_samples, subst_pairT, subst_embed, GaussianEuclideanDistanceName.subst_fraction, PTm.subst_num,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using row
  exact bound_congr (.eqRefl _) (sum_multiply weightBody C N X)
    (sum_bound _ _ _ _ _ rows)

def unweightedMean (a X : PTm n) : PTm n :=
  let N := sampleCount a
  qmul (embed (fraction one N)) (sum weightBody N X)

def weightedMean (a T X z : PTm n) : PTm n :=
  let N := sampleCount a
  qmul (embed (fraction one N)) (sum weightedBody N (weightedData (samples a T) X z))

/-- Averaging on the same orbit leaves the factor 800 unchanged. -/
theorem weighted_mean_bound (a T X z : PTm n) (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20))
    (hX : Γ ⊢[PRAAx] nonnegativeRows X (sampleCount a)) :
    Γ ⊢[PRAAx] boundBy (weightedMean a T X z)
      (qmul (embed (fraction (num 800) one)) (unweightedMean a X)) := by
  let N := sampleCount a
  let s := embed (fraction one N)
  let c : PTm n := embed (fraction (num 800) one)
  let m := sum weightBody N X
  have hN : Γ ⊢[PRAAx] le one N := GaussianBalancedRadiusSyntax.unit_positive (succ a)
  have hp : Γ ⊢[PRAAx] sign (fraction one N) :=
    GaussianRationalL1.nonnegative_of_representation _ _ _ hN (fraction_represents _ _ hN)
  have swap : Γ ⊢[PRAAx] qmul s (qmul c m) ≐ qmul c (qmul s m) :=
    (GaussianReciprocalHorner.qmul_associative s c m).eqSymm.eqTrans
      ((GaussianRationalSyntheticDivision.qmul_congr (GaussianRationalPowerAlgebra.qmul_commutative s c)
        (.eqRefl m)).eqTrans (GaussianReciprocalHorner.qmul_associative c s m))
  exact bound_congr (.eqRefl _) swap
    (multiply_bound _ _ _ _ (embedded_own_bound _ hp) (weighted_sum_bound a T X z hz hX))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeMean
