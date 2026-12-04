import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskCircularMeanError

/-! # The original counted-disk receiver with a positive-degree moment budget -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCircularCountFromMoments

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qzero qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalClosedNormBall (closureDenominator)
open GaussianUniformFiniteSumBound (summandsBounded)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskBlaschkeFactorization (linearProduct)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer denominatorBuffer)
open CountedDiskBlaschkeCircularMean (circleRows circularMean count_at_circular_mean)
open CountedDiskCircularPowerExpansion (weightedBody weightedData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original count follows when the positive-degree moments of
the actual remainder pay the exact center approximation budget. -/
theorem count_at_positive_degree_bounds (P C R d N S m M β E D : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d)
    (hroot : Γ ⊢[PRAAx] rootRadii R N) (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] circleRows P C R N S m M)
    (hcenter : Γ ⊢[PRAAx] evaluate P qzero ≐ qmul (evaluate C qzero) (linearProduct R N qzero))
    (hf : Γ ⊢[PRAAx] lower (evaluate P qzero) one two)
    (hM : Γ ⊢[PRAAx] le (two*M) (pw two β))
    (hmoments : Γ ⊢[PRAAx] summandsBounded (shiftBody weightedBody) (d+N)
      (weightedData (remainderBuffer C R d N) (d+N) S m) E D)
    (hpaid : Γ ⊢[PRAAx] le (((d+N)*E)*closureDenominator (evaluate (remainderBuffer C R d N) qzero) M) (m*D)) :
    Γ ⊢[PRAAx] le N (num 11*β) := by
  let B := remainderBuffer C R d N
  let z := evaluate B qzero
  let K := closureDenominator z M
  have degree : Γ ⊢[PRAAx] length B ≐ succ (d+N) :=
    GaussianRationalPolynomialProduct.product_length C (denominatorBuffer R N) d N
  have hK : Γ ⊢[PRAAx] le one K := le_add_left _ _
  have momentError : Γ ⊢[PRAAx] distanceBounded z (circularMean B S m) ((d+N)*E) (m*D) :=
    CountedDiskCircularMeanError.center_distance B (d+N) S m E D degree hm hD hmoments
  have close : Γ ⊢[PRAAx] distanceBounded z (circularMean B S m) one K :=
    GaussianRationalDistanceOrder.distance_radius_mono z (circularMean B S m) ((d+N)*E) (m*D) one K
      (positive_product m D hm hD) hK (le_congr (.eqRefl _) (one_mul (m*D)).eqSymm hpaid) momentError
  exact count_at_circular_mean P C R d N S m M β hc hroot hm hrows hcenter hf hM close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCircularCountFromMoments
