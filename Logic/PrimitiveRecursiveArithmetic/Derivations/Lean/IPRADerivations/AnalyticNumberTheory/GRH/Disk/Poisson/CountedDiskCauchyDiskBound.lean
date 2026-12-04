import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskCauchyPolynomialError
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalClosedNormBall
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound

/-! # Moving the original unit-circle cap to the inward chart -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyDiskBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded qnormSq subst_bounded)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left bounded_product_one)
open GaussianRationalDivisionByNatural (inverse_bound)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalClosedNormBall (closureDenominator bounded_of_close)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open GaussianRationalCoefficientRecursion (inversePoint)
open GaussianRationalFiniteSum (sum)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskPoissonPolynomialError (precision)
open CountedDiskCauchyPolynomialError (depth orbitPrecision paidMean paid_polynomial_mean)
open CountedDiskCauchyPolynomialMean (evaluationBody evaluationData evaluation_at weight subst_evaluationData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def circleCap (C a T M : PTm n) : Fm PTm n :=
  let S := samples a T
  let m := sampleCount a
  .all (lt (var 0) (Syn.shift m) ⟶ bounded (evaluate (Syn.shift C) (entry (Syn.shift S) (var 0))) (Syn.shift M) one)

private theorem mean_bound (C a T w K M : PTm n)
    (hw : Γ ⊢[PRAAx] bounded w (num 14) (num 15))
    (hc : Γ ⊢[PRAAx] circleCap C a T M) :
    Γ ⊢[PRAAx] bounded (CountedDiskCauchyPolynomialMean.polynomialMean C (samples a T)
      (pairT w K) (sampleCount a)) (num 15*M) one := by
  let S := samples a T
  let m := sampleCount a
  let V := pairT w K
  let Y := evaluationData C S V
  let B := num 15*M
  have rows : Γ ⊢[PRAAx] summandsBounded evaluationBody m Y B one := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let A := Syn.shift a
    let P := Syn.shift T
    let U := Syn.shift C
    let W := Syn.shift w
    let J := Syn.shift K
    let z := entry (samples A P) (var 0)
    let E := Syn.shift M
    have index : Δ ⊢[PRAAx] lt (var 0) (sampleCount A) := by
      simpa only [Δ,m,A,Syn.shift,subst_sampleCount] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have u : Δ ⊢[PRAAx] qnormSq z ≐ fraction one one :=
      (orbit_entry_unit _ _ _ index (GaussianRationalDyadicOrbit.rotation_unit A P)).andE₂
    have radius : Δ ⊢[PRAAx] bounded W (num 14) (num 15) := by
      simpa only [W,Δ,Fm.shift,Syn.shift,subst_bounded,PTm.subst_num] using hw.shift.wk
    have p : Δ ⊢[PRAAx] bounded (evaluate U z) E one := by
      have old : Δ ⊢[PRAAx] bounded (evaluate U (entry (Syn.shift S) (var 0))) E one :=
        hc.allOpen.wk.impE Prf.hyp0
      simpa only [z,S,A,P,Syn.shift,subst_samples] using old
    have read : Δ ⊢[PRAAx] weight z (pairT W J) ≐ CountedDiskCauchyKernel.weight W z J := by
      unfold weight
      ipra_congr (CountedDiskCauchyKernel.weight (var 0) (var 1) (var 2) : PTm 3)
        with [fst_pair _ _, .eqRefl _, snd_pair _ _]
    have product := bounded_product_one (CountedDiskCauchyKernel.weight_bound W z J radius u) p
    have row := (evaluation_at (Γ := Δ) U (samples A P) (pairT W J) (var 0)).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr read (.eqRefl _))
    have result := bound_congr row.eqSymm (.eqRefl _) (.eqRefl _) product
    simpa only [Δ,m,Y,S,V,B,U,A,P,W,J,z,E,Syn.shift,subst_pairT,subst_evaluationData,
      subst_samples,PTm.subst_num,PTm.subst_mul,PTm.subst_zero,PTm.subst_succ] using result
  have sumBound := uniform_sum_bound evaluationBody m Y B one (le_refl one) rows
  have hm : Γ ⊢[PRAAx] le one m := unit_positive _
  have product := GaussianRationalReciprocal.bounded_product_one_right hm (inverse_bound m hm) sumBound
  exact bounded_radius_mono _ _ _ _ _ hm (le_refl one)
    (le_congr (by ipra_ring) (by dsimp only [B]; ipra_ring) (le_refl (m*B))) product

/-- The same original polynomial is bounded on the inward radius by fifteen
times its supplied bound on the computed outer circle. -/
theorem inward_cap (C d w M : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hw : Γ ⊢[PRAAx] bounded w (num 14) (num 15))
    (hc : let k := binaryLength (closureDenominator (evaluate C w) (num 15*M))
      Γ ⊢[PRAAx] circleCap C (depth d) (orbitPrecision d (precision C d k)) M) :
    Γ ⊢[PRAAx] bounded (evaluate C w) (num 15*M) one := by
  let f := evaluate C w
  let B := num 15*M
  let D := closureDenominator f B
  let k := binaryLength D
  let a := depth d
  let T := orbitPrecision d (precision C d k)
  have wb : Γ ⊢[PRAAx] bounded w one one :=
    bounded_radius_mono _ _ _ _ _ (Common.one_le_succ _) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (le_succ_self (num 14))) hw
  have cap : Γ ⊢[PRAAx] bounded (paidMean C d w k) B one :=
    mean_bound C a T w (succ d) M hw hc
  have near := paid_polynomial_mean C d w k hC wb
  have hD : Γ ⊢[PRAAx] le one D := le_add_left _ _
  have exactRadius := distance_radius_mono _ _ _ _ _ _ (unit_positive k) hD
    (le_congr (one_mul _).eqSymm (one_mul _).eqSymm (binary_length_correct D).andE₁) near
  exact bounded_of_close f _ B cap (distance_symmetric _ _ _ _ hD exactRadius)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyDiskBound
