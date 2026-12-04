import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskCauchyUnitCircle
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskDyadicMean

/-! # Recover the exact cap at the center from the original unit circle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskUnitCenteredMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalClosedNormBall (bounded_of_close)
open GaussianRationalReciprocal (bound_congr)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open CountedDiskBlaschkeCircularMean (circularMean evaluationBody evaluation_at)
open CountedDiskDyadicMean (samples sampleCount sample_row_unit sample_count_positive paid_mean
  subst_samples subst_sampleCount)
open CountedDiskCauchyUnitCircle (unitCircleCap unit_cap_at subst_unitCircleCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The computed rational-circle mean gives the same integer cap at zero,
with no inward-radius amplification or rounding loss. -/
theorem center_upper (G d M : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (hc : Γ ⊢[PRAAx] unitCircleCap G M) :
    Γ ⊢[PRAAx] bounded (evaluate G qzero) M one := by
  let Z := samples G d M
  let m := sampleCount d
  have hm : Γ ⊢[PRAAx] le one m := sample_count_positive d
  have rows : Γ ⊢[PRAAx] summandsBounded evaluationBody m (pairT G Z) M one := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let C := Syn.shift G
    let D := Syn.shift d
    let K := Syn.shift M
    let S := samples C D K
    let z := entry S (var 0)
    have h : Δ ⊢[PRAAx] unitCircleCap C K := by
      simpa only [Δ,C,K,Fm.shift,Syn.shift,subst_unitCircleCap] using hc.shift.wk
    have index : Δ ⊢[PRAAx] lt (var 0) (sampleCount D) := by
      simpa only [Δ,D,m,Syn.shift,subst_sampleCount] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have cap := unit_cap_at C K z h (sample_row_unit C D K (var 0) index)
    have eq := evaluation_at (Γ := Δ) C S (var 0)
    have bound := bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) cap
    simpa only [Δ,C,D,K,Z,S,Syn.shift,subst_pairT,subst_samples,PTm.subst_succ,PTm.subst_zero]
      using bound
  have mean : Γ ⊢[PRAAx] bounded (circularMean G Z m) M one :=
    GaussianRationalDivisionByNatural.average_bound _ M one m hm (le_refl one)
      (uniform_sum_bound evaluationBody m (pairT G Z) M one (le_refl one) rows)
  exact bounded_of_close _ _ M mean (paid_mean G d M hG)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskUnitCenteredMean
