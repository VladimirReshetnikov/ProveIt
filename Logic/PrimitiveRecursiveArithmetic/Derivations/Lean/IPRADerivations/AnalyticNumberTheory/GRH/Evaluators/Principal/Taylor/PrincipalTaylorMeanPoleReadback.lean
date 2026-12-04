import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPoleTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPoleCorrection

/-! The mean pole boundary in the original coefficient program is
the density times the anchor boundary used by the pole suffix proof. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorMeanPoleReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_multiply radius_congr)
open GaussianRationalHorner (canonical qadd qmul)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr power)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarExponentialDiagonal (coefficient)
open PrincipalTaylorPoleCorrection (mean mean_bounded boundaryCoefficient)
open PrincipalTaylorHarmonicIncrement (input)
open PrincipalTaylorBoundaryWeight (bareBoundary)
open PrincipalTaylorPoleLinear (weightedCoefficient weighted_coefficient_at)
open PrincipalTaylorPoleDefect (boundary)
open PrincipalTaylorPoleTail (suffix original_pole_suffix_bound_at)
open NonprincipalTaylorWideWeight (radiusNumerator radiusNumeratorAt)
open NonprincipalOuterGainDyadicRate (blockWidth)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem left_swap (x y z : PTm n) :
    Γ ⊢[PRAAx] qmul x (qmul y z) ≐ qmul y (qmul x z) :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

theorem boundary_readback (q p A z N j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (power z j) (boundaryCoefficient q N p A j) ≐
      qmul (mean q) (boundary p A z N j) := by
  let W := NonprincipalTaylorWeightBounds.weight p A j N
  let Z := power z j
  let R := radiusPoint N one
  let F := radiusPoint one (pw N A)
  let M := mean q
  let X := coefficient (input p z N) j
  have align := (radius_multiply (Γ := Γ) N one one (pw N A) (le_refl one) (pw_one_le hN A)).eqTrans
    (radius_congr (Common.mul_one_right N) (one_mul _))
  have readInner : Γ ⊢[PRAAx] qmul Z (qmul R W) ≐ boundary p A z N j :=
    (left_swap Z R W).eqTrans ((qmul_congr (.eqRefl _) (weighted_coefficient_at p A z N j hN).eqSymm).eqTrans
      ((qmul_associative R F X).eqSymm.eqTrans (qmul_congr align (.eqRefl _))))
  exact (left_swap Z M (qmul R W)).eqTrans (qmul_congr (.eqRefl _) readInner)

/-- The positive-degree mean contribution of the original pole
coefficient has the same cutoff payment, including its literal stored
boundary change. -/
theorem mean_pole_suffix_bound_at (f : ℕ) (q p a z H L j s : PTm n)
    (hf : Γ ⊢[PRAAx] le one (num f)) (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f (succ a)) (succ (num f)))
    (hH : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) H) :
    let A := succ (succ a)
    let Z := power z (succ j)
    let B₁ := qmul Z (boundaryCoefficient q (H+L) p A (succ j))
    let B₀ := qmul Z (boundaryCoefficient q H p A (succ j))
    Γ ⊢[PRAAx] bounded (qadd (qsub B₁ B₀) (qmul (mean q) (suffix p a z (succ H) L j)))
      ((num 4*blockWidth f)*A*A+num 4*A) (unit s) := by
  let A := succ (succ a)
  let C := (num 4*blockWidth f)*A*A+num 4*A
  let M := mean q
  let B := boundary p A z (H+L) (succ j)
  let E := boundary p A z H (succ j)
  let T := suffix p a z (succ H) L j
  let Z := power z (succ j)
  let B₁ := qmul Z (boundaryCoefficient q (H+L) p A (succ j))
  let B₀ := qmul Z (boundaryCoefficient q H p A (succ j))
  have hpos := le_trans (unit_positive (Γ := Γ) _) hH
  have w₁ := boundary_readback q p A z (H+L) (succ j) (le_trans hpos (le_add_right _ _))
  have w₀ := boundary_readback q p A z H (succ j) hpos
  have read : Γ ⊢[PRAAx] qadd (qsub B₁ B₀) (qmul M T) ≐ qmul M (qadd (qsub B E) T) :=
    (qadd_congr ((qsub_congr w₁ w₀).eqTrans (GaussianRationalRoundedPower.multiplication_difference M B E))
        (.eqRefl _)).eqTrans (GaussianRationalCoefficientScaling.qmul_add M _ _).eqSymm
  exact bound_congr read.eqSymm (one_mul C) (.eqRefl _)
    (GaussianRationalReciprocal.bounded_product_one_left (unit_positive s) (mean_bounded q hq)
      (original_pole_suffix_bound_at f p a z H L j s hf hc hz hH))

theorem mean_pole_suffix_bound (q p a z H L j s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator (succ a)) (num 128))
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) H) :
    let A := succ (succ a)
    let Z := power z (succ j)
    let B₁ := qmul Z (boundaryCoefficient q (H+L) p A (succ j))
    let B₀ := qmul Z (boundaryCoefficient q H p A (succ j))
    Γ ⊢[PRAAx] bounded (qadd (qsub B₁ B₀) (qmul (mean q) (suffix p a z (succ H) L j)))
      (num 1028*A*A+num 4*A) (unit s) := by
  let A := succ (succ a)
  have h : Γ ⊢[PRAAx] le (unit (blockWidth 127*s)) H :=
    le_congr (congrAp2 powF (by change Γ ⊢[PRAAx] num 257*s ≐ succ (two*succ (num 127))*s; ipra_ring)
      (.eqRefl two)) (.eqRefl _) hH
  have factor : Γ ⊢[PRAAx] num 4*blockWidth 127 ≐ (num 1028 : PTm n) := by
    change Γ ⊢[PRAAx] num 4*succ (two*succ (num 127)) ≐ num 1028
    ipra_ring
  exact bound_congr (.eqRefl _) (congrAdd (congrMul (congrMul factor (.eqRefl A)) (.eqRefl A)) (.eqRefl _)) (.eqRefl _)
    (mean_pole_suffix_bound_at 127 q p a z H L j s (Common.one_le_succ (num 126)) hq hc hz h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorMeanPoleReadback
