import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskCauchyDiskBound
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskRemainderNormMargin

/-! # Apply one original unit-circle cap to the reflected remainder -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyUnitCircle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical subst_canonical evaluate subst_evaluate)
open GaussianRationalMetric (bounded qnormSq subst_bounded subst_qnormSq)
open GaussianRationalLowerBounds (lower)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskCauchyDiskBound (circleCap inward_cap)
open CountedDiskMercatorFactor (circleRadius chartPoint)
open CountedDiskAffineBoundaryCap (circleData)
open CountedDiskAffineNormMargin (normExponent)
open CountedDiskMercatorSchedule (outsideRoots)
open CountedDiskPoissonKernelMean (query)
open CountedDiskRemainderNormMargin (boundaryRemainderCap normalization remainder_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitCircleCap (G M : PTm n) : Fm PTm n :=
  .all ((canonical (var 0) ⋏ qnormSq (var 0) ≐ fraction one one) ⟶
    bounded (evaluate (Syn.shift G) (var 0)) (Syn.shift M) one)

ipra_subst unitCircleCap [subst_canonical,Syn.subst_shift,Syn.shift_subst]

/-- Instantiate the uniform cap at one original canonical unit query. -/
theorem unit_cap_at (G M z : PTm n) (h : Γ ⊢[PRAAx] unitCircleCap G M)
    (hu : Γ ⊢[PRAAx] canonical z ⋏ qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded (evaluate G z) M one := by
  have rule : Γ ⊢[PRAAx] (canonical z ⋏ qnormSq z ≐ fraction one one) ⟶ bounded (evaluate G z) M one := by
    simpa only [unitCircleCap,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,subst_canonical,subst_bounded,
      subst_evaluate,subst_qnormSq,subst_fraction,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,PTm.subst_succ,PTm.subst_zero] using h.allE z
  exact rule.impE hu

theorem cap_on_circle (G M a T : PTm n) (h : Γ ⊢[PRAAx] unitCircleCap G M) :
    Γ ⊢[PRAAx] circleCap G a T M := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (sampleCount a)) :: Γ.map Fm.shift
  let A := Syn.shift a
  let P := Syn.shift T
  let Z := samples A P
  let z := entry Z (var 0)
  let C := Syn.shift G
  let E := Syn.shift M
  have h' : Δ ⊢[PRAAx] unitCircleCap C E := by
    simpa only [Δ,C,E,Fm.shift,Syn.shift,subst_unitCircleCap] using h.shift.wk
  have index : Δ ⊢[PRAAx] lt (var 0) (sampleCount A) := by
    simpa only [Δ,A,Syn.shift,subst_sampleCount] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
  have unit : Δ ⊢[PRAAx] canonical z ⋏ qnormSq z ≐ fraction one one :=
    orbit_entry_unit _ _ _ index (GaussianRationalDyadicOrbit.rotation_unit A P)
  simpa only [Δ,C,E,z,Z,A,P,Syn.shift,subst_samples] using unit_cap_at C E z h' unit

/-- Transfer the unit-circle cap to the actual inward orbit after
multiplying its radius by 14/15. -/
theorem cap_on_inward_orbit (G d R U B M : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hcap : Γ ⊢[PRAAx] unitCircleCap G M) :
    Γ ⊢[PRAAx] boundaryRemainderCap G R U B (num 15*M) := by
  let Z := (circleData R U B).1
  let m := (circleData R U B).2
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let z := entry (Syn.shift Z) (var 0)
  let C := Syn.shift G
  let D := Syn.shift d
  let K := Syn.shift M
  have unit : Δ ⊢[PRAAx] qnormSq z ≐ fraction one one := by
    let N := length R+length U
    let Q := CountedDiskMercatorSchedule.denominator U
    let k := CountedDiskAffineNormMargin.observationClock B
    let b := CountedDiskAffineLogHarnack.baseDegree N Q k
    let P := CountedDiskMercatorSum.polynomial (CountedDiskMercatorSchedule.slopes R U) N b
    let p := CountedDiskPoissonPolynomialError.precision P b (k+num 4)
    let a := CountedDiskPoissonKernelMean.meanDepth b p
    let t := CountedDiskPoissonKernelMean.meanOrbitPrecision b p
    have index : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (sampleCount a)) := Prf.hyp0
    have idx : Δ ⊢[PRAAx] lt (var 0) (sampleCount (Syn.shift a)) := by
      simpa only [Syn.shift,subst_sampleCount] using index
    have read : Δ ⊢[PRAAx] qnormSq (entry (samples (Syn.shift a) (Syn.shift t)) (var 0)) ≐ fraction one one :=
      (orbit_entry_unit _ _ _ idx (GaussianRationalDyadicOrbit.rotation_unit (Syn.shift a) (Syn.shift t))).andE₂
    change Δ ⊢[PRAAx] qnormSq (entry (Syn.shift (samples a t)) (var 0)) ≐ fraction one one
    simpa only [Syn.shift,subst_samples] using read
  have c : Δ ⊢[PRAAx] unitCircleCap C K := by
    simpa only [C,K,Δ,Fm.shift,Syn.shift,subst_unitCircleCap] using hcap.shift.wk
  have size : Δ ⊢[PRAAx] length C ≐ succ D := by
    simpa only [C,D,Δ,Syn.shift,LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,PTm.subst_succ]
      using (Order.shift_eq hG).wk
  have h15 : Δ ⊢[PRAAx] le one (num 15) := Common.one_le_succ (num 14)
  have inner : Δ ⊢[PRAAx] bounded (chartPoint z) (num 14) (num 15) :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
      (bounded_product_one_right h15 (GaussianDominantPairAlgebra.radius_bounded (num 14) (num 15) h15)
        (GaussianRationalPowerAlgebra.unit_bounded z unit))
  change Δ ⊢[PRAAx] bounded (evaluate C (chartPoint z)) (Syn.shift (num 15*M)) one
  simpa only [K,Syn.shift,PTm.subst_num,PTm.subst_mul] using
    inward_cap C D (chartPoint z) K size inner (cap_on_circle C K _ _ c)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyUnitCircle
