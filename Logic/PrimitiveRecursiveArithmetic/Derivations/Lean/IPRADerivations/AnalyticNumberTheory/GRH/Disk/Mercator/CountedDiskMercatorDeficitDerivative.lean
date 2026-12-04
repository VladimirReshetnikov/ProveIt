import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorDerivativeTail
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference

/-! The finite deficit differentiates to the negative affine factor sum,
at exactly the stored degree of the original logarithm. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorDeficitDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative subst_qnegative)
open GaussianRationalSyntheticDivision (qone qadd_congr qzero_add)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalMonicReduction (constant)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RationalGaussianEmbedding (embed)
open RetainedHorizontalLogDerivativePolynomial (derivative derivativeBody derivativeData)
open CountedDiskMercatorDerivative (derivative_add derivative_constant derivative_scaled derivative_polynomial factorSum)
open CountedDiskMercatorDeficit (deficit degree charge logBuffer)
open CountedDiskMercatorSum (polynomial_evaluation slopesBounded)
open CountedDiskMercatorDerivativeTail (exactSum paid_deficit_degree_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The fixed boundary charge contributes zero, and the other term is
the exact negative derivative of the stored logarithm. -/
theorem derivative_log (S N D B ξ : PTm n) :
    let d := degree N D B
    Γ ⊢[PRAAx] derivative (deficit S N D B) d ξ ≐ qnegative (derivative (logBuffer S N D B) d ξ) := by
  let d := degree N D B
  let P := logBuffer S N D B
  let C := constant (embed (charge N D B)) (succ d)
  let M : PTm n := qnegative qone
  let x := derivative P d ξ
  have len : Γ ⊢[PRAAx] length P ≐ succ d := (polynomial_evaluation S N d ξ).andE₁
  have xC : Γ ⊢[PRAAx] GaussianRationalHorner.canonical x := sum_canonical derivativeBody (succ d) (derivativeData P d ξ)
  have unit : Γ ⊢[PRAAx] qmul qone x ≐ x := (qmul_commutative _ _).eqTrans (qmul_one_right _ xC)
  have negate : Γ ⊢[PRAAx] qnegative (qmul qone x) ≐ qnegative x := by
    ipra_congr (qnegative (var 0) : PTm 1) with [unit] using [subst_qnegative]
  have sign : Γ ⊢[PRAAx] qmul M x ≐ qnegative x :=
    (GaussianInverseBinomialRows.negative_product qone x).eqSymm.eqTrans negate
  have read : Γ ⊢[PRAAx] derivative (deficit S N D B) d ξ ≐
      qadd (derivative C d ξ) (derivative (scaled P M) d ξ) := derivative_add C (scaled P M) d ξ
  exact read.eqTrans ((qadd_congr (derivative_constant (embed (charge N D B)) d ξ)
    ((derivative_scaled P M d ξ len).eqTrans sign)).eqTrans
      (qzero_add _ (GaussianRationalMetric.qnegative_canonical x)))

/-- This is the exact finite sum with the sign appearing in the deficit,
before using any analytic remainder bound. -/
theorem derivative_factors (S N D B ξ : PTm n) :
    let d := degree N D B
    Γ ⊢[PRAAx] derivative (deficit S N D B) d ξ ≐ qnegative (factorSum S N d ξ) := by
  let d := degree N D B
  have v : Γ ⊢[PRAAx] derivative (logBuffer S N D B) d ξ ≐ factorSum S N d ξ :=
    derivative_polynomial S N d ξ
  have e : Γ ⊢[PRAAx] qnegative (derivative (logBuffer S N D B) d ξ) ≐ qnegative (factorSum S N d ξ) := by
    ipra_congr (qnegative (var 0) : PTm 1) with [v] using [subst_qnegative]
  exact (derivative_log S N D B ξ).eqTrans e

/-- The scheduled one-unit tail also holds for the original signed
deficit derivative and the exact affine reciprocal sum. -/
theorem paid_signed_deficit_tail (S N D B ξ : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] slopesBounded S N D)
    (hξ : Γ ⊢[PRAAx] bounded ξ (num 19) (num 20)) :
    let d := degree N D B
    Γ ⊢[PRAAx] distanceBounded (derivative (deficit S N D B) d ξ) (qnegative (exactSum S N ξ)) one one :=
  GaussianRationalDistanceOrder.distance_congr (derivative_log S N D B ξ).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianNamedDifference.negative_distance _ _ _ _ (le_refl one) (paid_deficit_degree_tail S N D B ξ hD hS hξ))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorDeficitDerivative
