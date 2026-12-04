import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorCommonSampling
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorWideCutoffTail

/-!
# Short-prefix sampling on the wider absolute-convergence disk

The original Taylor degree and both common clocks are retained. The
caller supplies the short cutoff and the same term-count payment as
in the unit-disk comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorWidePrunedSampling

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalFubini (rowSumBody)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (distanceBounded bounded)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorTable (scheduledTable)
open NonprincipalTaylorCoefficientProgram (cutoff)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorCommonSampling (exponentialData rootClock logClock errorCost scheduled_common_sampling_at_anchor_radius)
open RetainedTaylorFiniteExponential (cell)
open RetainedTaylorWideCutoffTail (wideRadiusNumerator anchor_decomposition shared_cutoff_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem wide_inside_anchor_radius (J z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (wideRadiusNumerator J) (num 128)) :
    Γ ⊢[PRAAx] bounded z (succ (anchor J)) one := by
  have split : Γ ⊢[PRAAx] succ (anchor J) ≐ RetainedTaylorWideCutoffTail.reducedAnchor J+num 4 :=
    (congrSucc (anchor_decomposition J)).eqTrans (by ipra_ring)
  have h : Γ ⊢[PRAAx] le (wideRadiusNumerator J*one) (succ (anchor J)*num 128) :=
    le_of_eq_add (d := num 385)
      ((congrMul split (.eqRefl _)).eqTrans (by unfold wideRadiusNumerator NonprincipalTaylorWideWeight.radiusNumerator; ipra_ring))
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (Common.one_le_succ (num 127)) (le_refl one) h hz

/-- The original scheduled evaluation agrees with the same shared-clock
short fold and dyadic error budget on the wider clipped report disk. -/
theorem scheduled_short_cutoff_sampling (q b J k v z H : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (wideRadiusNumerator J) (num 128))
    (hH : Γ ⊢[PRAAx] le one H)
    (hHN : Γ ⊢[PRAAx] le H (cutoff q J (coefficientPrecisionFor q J k)))
    (pay : Γ ⊢[PRAAx] le (termCountFor q J k*unit v) H) :
    let M := termCountFor q J k
    let T := entry (block q) b
    Γ ⊢[PRAAx] distanceBounded
      (sum (rowSumBody cell) H (pairT M (exponentialData q b J k z)))
      (evaluate (scheduledTable (sndT T) q (fstT T) J k) z) (pw (num 3) (num 8)+errorCost) (unit v) := by
  let s := coefficientPrecisionFor q J k
  let N := cutoff q J s
  let M := termCountFor q J k
  let L := monus N H
  let x := exponentialData q b J k z
  let R : PTm n := pw (num 3) (num 8)
  let f := rowSumBody cell
  have e : Γ ⊢[PRAAx] N ≐ H+L := eq_add_of_le hHN
  have hm : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le (termCountFor_positive q J k)
  have left : Γ ⊢[PRAAx] sum f (H+L) (pairT (succ (pred M)) x) ≐ sum f N (pairT M x) :=
    sum_index_congr f e.eqSymm (congrPairT hm.eqSymm (.eqRefl _))
  have right : Γ ⊢[PRAAx] sum f H (pairT (succ (pred M)) x) ≐ sum f H (pairT M x) :=
    sum_index_congr f (.eqRefl H) (congrPairT hm.eqSymm (.eqRefl _))
  have err : Γ ⊢[PRAAx] distanceBounded (sum f N (pairT M x)) (sum f H (pairT M x)) (M*R) H :=
    distance_congr left right (congrMul hm.eqSymm (.eqRefl R)) (.eqRefl H)
      (shared_cutoff_distance q b J (rootClock q J k) (logClock q J k) z H L (pred M) hq hb hH hc hz)
  have budget : Γ ⊢[PRAAx] le ((M*R)*unit v) (R*H) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left R pay)
  have d := unit_positive (Γ := Γ) v
  exact distance_triangle_same _ _ _ _ _ _ d
    (distance_symmetric _ _ _ _ d (distance_radius_mono _ _ _ _ _ _ hH d budget err))
    (scheduled_common_sampling_at_anchor_radius q b J k v z hq hb hk (wide_inside_anchor_radius J z hz))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorWidePrunedSampling
