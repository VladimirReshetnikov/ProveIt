import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralEulerRows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightScheduledFold

/-! Sum the principal Euler comparison with the original contour weights and window. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralEulerFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSumSegments (segment segment_lookup subst_segment)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianTaylorSplitLogDerivative (logDerivative)
open PrincipalPoleContourGuards (pole)
open PrincipalRightCorrectedFold (principalFoldBody foldWithPoleData fold_with_pole_body_at subst_foldWithPoleData)
open PrincipalRightLiteralEulerRows (modelRows modelValue modelWindow model_row_at subst_modelRows)
open PrincipalRightScheduledFold (scheduledRightFold)
open PrincipalTaylorSplit (roots source)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (queryRows query_lookup rowCount rowWeight subst_queryRows subst_weightRows weightRows weight_lookup)
open RetainedRightContourValueTransfer
  (product_at productBody weightedWindow weightNumerator weightDenominator weight_denominator_positive
    weight_bound window_index subst_weightNumerator subst_weightDenominator)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The pointwise comparisons at exactly those full-mesh rows used by the original window. -/
def windowRowsDistance (q J C a S H U X p E D : PTm n) : Fm PTm n :=
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let start := monus (s S*s H) (s U)
  let j := start+i
  let z := centeredVertex (s J) (s S) (s H) (two*s S) j
  .all (lt i (two*s U) ⟶ distanceBounded
    (qsub (logDerivative (s C) z) (reciprocal (qsub z (s a))))
    (modelValue (s q) (s J) (s C) (s S) (s H) (s X) (s p) j) (s E) (s D))

private theorem window_comparison (K y h q J C R a S H U X p E D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] windowRowsDistance q J C a S H U X p E D) :
    Γ ⊢[PRAAx] distanceBounded
      (sum principalFoldBody (two*U) (foldWithPoleData C R a (windowQueries J S H U) (windowWeights K y h S H U)))
      (weightedWindow K y h S H U (modelRows q J C S H X p))
      ((two*U)*(weightNumerator y h*E)) (weightDenominator h S*D) := by
  let M := two*U
  let V := windowQueries J S H U
  let W := windowWeights K y h S H U
  let A := segment (modelRows q J C S H X p) (monus (S*H) U) M
  let N := weightNumerator y h
  let B := weightDenominator h S
  have hB := weight_denominator_positive h S hh hS
  change Γ ⊢[PRAAx] distanceBounded (sum principalFoldBody M (foldWithPoleData C R a V W))
    (sum productBody M (pairT W A)) (M*(N*E)) (B*D)
  refine sum_distance principalFoldBody productBody M (foldWithPoleData C R a V W) (pairT W A)
    (N*E) (B*D) (positive_product _ _ hB hD) (.allI (.impI ?_))
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let start := monus (s S*s H) (s U)
  let j := start+i
  let Δ := lt i (two*s U) :: Γ.map Fm.shift
  let z := centeredVertex (s J) (s S) (s H) (two*s S) j
  let w := rowWeight (s K) (s y) (s h) (s S) (s H) j
  let V' := windowQueries (s J) (s S) (s H) (s U)
  let W' := windowWeights (s K) (s y) (s h) (s S) (s H) (s U)
  let A₀ := modelRows (s q) (s J) (s C) (s S) (s H) (s X) (s p)
  let A' := segment A₀ start (two*s U)
  have hi : Δ ⊢[PRAAx] lt i (two*s U) := Prf.hyp0
  have hUs : Δ ⊢[PRAAx] le (s U) (s S*s H) := by
    simpa only [s,Δ,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hU.shift.wk
  have hj : Δ ⊢[PRAAx] lt j (rowCount (s S) (s H)) := window_index (s S) (s H) (s U) i hUs hi
  have ev : Δ ⊢[PRAAx] entry V' i ≐ z :=
    (segment_lookup (queryRows (s J) (s S) (s H)) start (two*s U) i hi).eqTrans (query_lookup _ _ _ _ hj)
  have ew : Δ ⊢[PRAAx] entry W' i ≐ w :=
    (segment_lookup (weightRows (s K) (s y) (s h) (s S) (s H)) start (two*s U) i hi).eqTrans (weight_lookup _ _ _ _ _ _ hj)
  have ep : Δ ⊢[PRAAx] logDerivative (s C) (entry V' i) ≐ logDerivative (s C) z := by
    ipra_congr (logDerivative (var 0) (var 1) : PTm 2) with [.eqRefl (s C),ev] using [logDerivative]
  have ea : Δ ⊢[PRAAx] reciprocal (qsub (entry V' i) (s a)) ≐ reciprocal (qsub z (s a)) := by
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [ev,.eqRefl (s a)]
  have em : Δ ⊢[PRAAx] entry A' i ≐ modelValue (s q) (s J) (s C) (s S) (s H) (s X) (s p) j :=
    (segment_lookup A₀ start (two*s U) i hi).eqTrans
    (model_row_at (s q) (s J) (s C) (s S) (s H) (s X) (s p) j hj)
  have left := (fold_with_pole_body_at (Γ := Δ) (s C) (s R) (s a) V' W' i).eqTrans
    (qmul_congr ew (qsub_congr ep ea))
  have right := (product_at (Γ := Δ) W' A' i).eqTrans (qmul_congr ew em)
  have point : Δ ⊢[PRAAx] distanceBounded
      (qsub (logDerivative (s C) z) (reciprocal (qsub z (s a))))
      (modelValue (s q) (s J) (s C) (s S) (s H) (s X) (s p) j) (s E) (s D) :=
    Prf.impE hd.allOpen.wk hi
  have wt := weight_bound (Γ := Δ) (s K) (s y) (s h) (s S) (s H) j
    (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk
  have dw := weight_denominator_positive (Γ := Δ) (s h) (s S) (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk
  have near := distance_mul_left dw (Order.shift_one_le hD).wk wt point
  simp only [V,W,A,M,N,B,Syn.shift,windowQueries,windowWeights,subst_segment,
    subst_queryRows,subst_weightRows,subst_modelRows,subst_foldWithPoleData,subst_pairT,
    subst_weightNumerator,subst_weightDenominator,PTm.subst_monus,PTm.subst_mul,two,PTm.subst_succ,PTm.subst_zero]
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) near

/-- The exact scheduled Taylor fold transfers any uniform row bound to
the weighted finite Euler model on the identical original window. -/
theorem scheduled_window_against_euler (K y h q J L S H U X p E D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] windowRowsDistance q J (source q J (succ (reportSplitStage q J L))) (pole J) S H U X p E D) :
    Γ ⊢[PRAAx] distanceBounded (scheduledRightFold K y h q J L S H U)
      (modelWindow K y h q J L S H U X p)
      ((two*U)*(weightNumerator y h*E)) (weightDenominator h S*D) :=
  window_comparison K y h q J (source q J (succ (reportSplitStage q J L))) (roots q J (reportSplitStage q J L))
    (pole J) S H U X p E D hy hh hS hU hD hd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralEulerFold
