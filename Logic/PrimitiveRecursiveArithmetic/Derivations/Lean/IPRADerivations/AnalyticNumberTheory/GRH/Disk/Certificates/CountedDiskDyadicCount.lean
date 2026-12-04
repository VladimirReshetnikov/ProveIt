import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskDyadicMean
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskCircularCountFromMoments

/-! # The counted-disk receiver on a computed rational circle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskDyadicCount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qzero qmul canonical)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded qnormSq)
open GaussianEuclideanDistanceName (fraction)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskBlaschkeFactorization (linearProduct)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer denominatorBuffer)
open CountedDiskBlaschkeCircularMean (circleRows remainder_mean_bound count_at_circular_mean)
open CountedDiskDyadicMean (samples sampleCount sample_row_unit sample_count_positive paid_mean)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original polynomial cap and selected-factor readback at the
computed unit observations. The circle geometry is already certified. -/
def boundaryValues (P C R N S m M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    let w := entry (Syn.shift S) (var 0)
    bounded (evaluate (Syn.shift P) w) (Syn.shift M) one ⋏
      evaluate (Syn.shift P) w ≐ qmul (evaluate (Syn.shift C) w) (linearProduct (Syn.shift R) (Syn.shift N) w))

private theorem computed_circle_rows (P C R d N M : PTm n)
    (hrows : Γ ⊢[PRAAx] boundaryValues P C R N
      (samples (remainderBuffer C R d N) (d+N) M) (sampleCount (d+N)) M) :
    Γ ⊢[PRAAx] circleRows P C R N
      (samples (remainderBuffer C R d N) (d+N) M) (sampleCount (d+N)) M := by
  let B := remainderBuffer C R d N
  let S := samples B (d+N) M
  let m := sampleCount (d+N)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let w := entry (Syn.shift S) (var 0)
  have index : Δ ⊢[PRAAx] lt (var 0) (sampleCount (Syn.shift (d+N))) := by
    simpa only [Δ, m, Syn.shift, CountedDiskDyadicMean.subst_sampleCount] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m))
  have coordinate : Δ ⊢[PRAAx] canonical w ⋏ qnormSq w ≐ fraction one one := by
    simpa only [Δ, w, S, m, Syn.shift, CountedDiskDyadicMean.subst_samples,
      CountedDiskDyadicMean.subst_sampleCount] using
      sample_row_unit (Γ := Δ) (Syn.shift B) (Syn.shift (d+N)) (Syn.shift M) (var 0) index
  have values : Δ ⊢[PRAAx] bounded (evaluate (Syn.shift P) w) (Syn.shift M) one ⋏
      evaluate (Syn.shift P) w ≐ qmul (evaluate (Syn.shift C) w) (linearProduct (Syn.shift R) (Syn.shift N) w) :=
    hrows.allOpen.wk.impE Prf.hyp0
  exact .andI coordinate.andE₁ (.andI coordinate.andE₂ values)

/-- The exact computed unit-circle bounds control the actual
remainder at the chart center at the same integer magnitude. -/
theorem center_bound_on_computed_circle (P C R d N M : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d)
    (hroot : Γ ⊢[PRAAx] rootRadii R N)
    (hrows : Γ ⊢[PRAAx] boundaryValues P C R N
      (samples (remainderBuffer C R d N) (d+N) M) (sampleCount (d+N)) M) :
    Γ ⊢[PRAAx] bounded (evaluate (remainderBuffer C R d N) qzero) M one := by
  let B := remainderBuffer C R d N
  let m := sampleCount (d+N)
  let S := samples B (d+N) M
  have hlen : Γ ⊢[PRAAx] length B ≐ succ (d+N) :=
    GaussianRationalPolynomialProduct.product_length C (denominatorBuffer R N) d N
  exact GaussianRationalClosedNormBall.bounded_of_close _ _ M
    (remainder_mean_bound P C R d N S m M hc hroot (sample_count_positive _)
      (computed_circle_rows P C R d N M hrows))
    (paid_mean B (d+N) M hlen)

/-- The actual computed circle needs only the boundary value
estimates and the exact factorization hypotheses to give the count. -/
theorem count_on_computed_circle (P C R d N M β : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d)
    (hroot : Γ ⊢[PRAAx] rootRadii R N)
    (hrows : Γ ⊢[PRAAx] boundaryValues P C R N
      (samples (remainderBuffer C R d N) (d+N) M) (sampleCount (d+N)) M)
    (hcenter : Γ ⊢[PRAAx] evaluate P qzero ≐ qmul (evaluate C qzero) (linearProduct R N qzero))
    (hf : Γ ⊢[PRAAx] lower (evaluate P qzero) one two)
    (hM : Γ ⊢[PRAAx] le (two*M) (pw two β)) :
    Γ ⊢[PRAAx] le N (num 11*β) := by
  let B := remainderBuffer C R d N
  let S := samples B (d+N) M
  let m := sampleCount (d+N)
  have degree : Γ ⊢[PRAAx] length B ≐ succ (d+N) :=
    GaussianRationalPolynomialProduct.product_length C (denominatorBuffer R N) d N
  have rows := computed_circle_rows P C R d N M hrows
  exact count_at_circular_mean P C R d N S m M β hc hroot (sample_count_positive (d+N))
    rows hcenter hf hM (paid_mean B (d+N) M degree)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskDyadicCount
