import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterTaylorAbelRows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterGainDyadicRate

/-!
# Shifted outer Taylor variation for finite Abel summation

The shifted fold still reads the literal sampled weights. Its positive
variation rows sum to the literal residual drops starting at the first
row of the window, so a dyadically small residual pays the whole suffix.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorAbelWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerConstantName (mesh mesh_positive)
open GaussianAbelVariation (weightDifference)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRadiusFiniteSum (rowBounds row_at)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open NonprincipalOuterGainDrop (dropBodyAt dropValue dropValueAt sumDrop sumDropAt)
open NonprincipalOuterGainDyadicRate (blockWidth sum_drop_dyadic_bound_at)
open NonprincipalOuterTaylorAbelRows
  (weightData scaledWeight scaledWeightAt weightBodyAt scaledDropBody scaledDropBodyAt dropScale dropScaleAt
    dropFactor dropDataAt scaled_drop_at_at)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev windowWeightBodyAt (f : ℕ) : PTm 2 := offB (weightBodyAt f)

def windowWeightData (p J j H : PTm n) : PTm n := pairT H (weightData p J j)

def windowDropDataAt (f : ℕ) (p J H : PTm n) : PTm n := pairT (dropScaleAt f J) (pairT (mesh p) (succ H))

ipra_subst windowWeightData [NonprincipalOuterTaylorAbelRows.subst_weightData]
ipra_subst windowDropDataAt [NonprincipalOuterTaylorAbelRows.subst_dropScaleAt, GammaEulerConstantName.subst_mesh]

theorem window_weight_at_at (f : ℕ) (p J j H i : PTm n) :
    Γ ⊢[PRAAx] inst2 (windowWeightBodyAt f) i (windowWeightData p J j H) ≐ scaledWeightAt f p J j (succ (H+i)) :=
  (offset_at (weightBodyAt f) H i (weightData p J j)).eqTrans (NonprincipalOuterTaylorAbelRows.weight_at_at f p J j (H+i))

theorem window_drop_at_at (f : ℕ) (p J H i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledDropBodyAt f) i (windowDropDataAt f p J H) ≐ qmul (dropScaleAt f J) (dropValueAt f (mesh p) (succ (H+i))) := by
  have e : Γ ⊢[PRAAx] dropValueAt f (mesh p) (succ H+i) ≐ dropValueAt f (mesh p) (succ (H+i)) := by
    ipra_congr (dropValueAt f (var 0) (var 1) : PTm 2) with [.eqRefl _,by ipra_ring]
  exact (multiply_body_at (dropBodyAt f) (dropScaleAt f J) i (pairT (mesh p) (succ H))).eqTrans
    (qmul_congr (.eqRefl _) ((NonprincipalOuterGainDrop.drop_at_at f (mesh p) (succ H) i).eqTrans e))

private theorem window_row_at (f : ℕ) (p J j H L i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] GaussianPositiveRadiusFiniteSum.boundBy
      (inst2 (weightDifference (windowWeightBodyAt f)) i (windowWeightData p J j H))
      (inst2 (scaledDropBodyAt f) i (windowDropDataAt f p J H)) := by
  let w := weightData p J j
  let d := dropDataAt f p J
  have ahead : Γ ⊢[PRAAx] lt (H+i) (H+L) :=
    le_congr (add_succ H i) (.eqRefl _) (add_le_add_left H hi)
  have h := row_at _ _ _ _ _ (H+i) (NonprincipalOuterTaylorAbelRows.row_bounds_at f p J j (H+L)) ahead
  have e : Γ ⊢[PRAAx] inst2 (weightDifference (windowWeightBodyAt f)) i (windowWeightData p J j H) ≐
      inst2 (weightDifference (weightBodyAt f)) (H+i) w := by
    rw [GaussianAbelVariation.weight_at,GaussianAbelVariation.weight_at]
    exact qsub_congr (offset_at (weightBodyAt f) H i w)
      ((offset_at (weightBodyAt f) H (succ i) w).eqTrans (congrInst2 (weightBodyAt f) (add_succ H i) (.eqRefl w)))
  have r : Γ ⊢[PRAAx] inst2 (scaledDropBodyAt f) i (windowDropDataAt f p J H) ≐ inst2 (scaledDropBodyAt f) (H+i) d :=
    (window_drop_at_at f p J H i).eqTrans (scaled_drop_at_at f p J (H+i)).eqSymm
  exact GaussianPositiveRadiusFiniteSum.bound_congr e.eqSymm r.eqSymm h

theorem window_row_bounds_at (f : ℕ) (p J j H L : PTm n) :
    Γ ⊢[PRAAx] rowBounds (weightDifference (windowWeightBodyAt f)) (scaledDropBodyAt f) L
      (windowWeightData p J j H) (windowDropDataAt f p J H) := by
  refine .allI (.impI ?_)
  simpa only [Syn.shift,subst_windowWeightData,subst_windowDropDataAt] using
    (window_row_at (Γ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift) f
      (Syn.shift p) (Syn.shift J) (Syn.shift j) (Syn.shift H) (Syn.shift L) (var 0) Prf.hyp0)

theorem window_scaled_drop_sum_at (f : ℕ) (p J H L : PTm n) :
    Γ ⊢[PRAAx] sum (scaledDropBodyAt f) L (windowDropDataAt f p J H) ≐
      qmul (dropScaleAt f J) (sumDropAt f (mesh p) (succ H) L) :=
  sum_multiply (dropBodyAt f) (dropScaleAt f J) L (pairT (mesh p) (succ H))

/-- The entire positive variation budget of any later window is
at most the existing report constant times the requested dyadic unit. -/
theorem window_scaled_drop_bound_at (f : ℕ) (p J H L s : PTm n)
    (hH : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) (succ H)) :
    Γ ⊢[PRAAx] bounded (sum (scaledDropBodyAt f) L (windowDropDataAt f p J H)) (dropFactor f*anchor J) (unit s) :=
  bound_congr (window_scaled_drop_sum_at f p J H L).eqSymm (Common.mul_one_right _) (.eqRefl _)
    (bounded_product_one_left (unit_positive s)
      (GaussianDominantPairAlgebra.radius_bounded (dropFactor f*anchor J) one (le_refl one))
      (sum_drop_dyadic_bound_at f (mesh p) s (succ H) L (mesh_positive p) hH))

abbrev windowWeightBody : PTm 2 := windowWeightBodyAt 127

def windowDropData (p J H : PTm n) : PTm n := windowDropDataAt 127 p J H

ipra_subst windowDropData [subst_windowDropDataAt]

theorem window_weight_at (p J j H i : PTm n) :
    Γ ⊢[PRAAx] inst2 windowWeightBody i (windowWeightData p J j H) ≐ scaledWeight p J j (succ (H+i)) :=
  window_weight_at_at 127 p J j H i

theorem window_drop_at (p J H i : PTm n) :
    Γ ⊢[PRAAx] inst2 scaledDropBody i (windowDropData p J H) ≐ qmul (dropScale J) (dropValue (mesh p) (succ (H+i))) :=
  window_drop_at_at 127 p J H i

theorem window_row_bounds (p J j H L : PTm n) :
    Γ ⊢[PRAAx] rowBounds (weightDifference windowWeightBody) scaledDropBody L
      (windowWeightData p J j H) (windowDropData p J H) :=
  window_row_bounds_at 127 p J j H L

theorem window_scaled_drop_sum (p J H L : PTm n) :
    Γ ⊢[PRAAx] sum scaledDropBody L (windowDropData p J H) ≐
      qmul (dropScale J) (sumDrop (mesh p) (succ H) L) :=
  window_scaled_drop_sum_at 127 p J H L

theorem window_scaled_drop_bound (p J H L s : PTm n)
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) (succ H)) :
    Γ ⊢[PRAAx] bounded (sum scaledDropBody L (windowDropData p J H)) (num 514*anchor J) (unit s) := by
  have h : Γ ⊢[PRAAx] le (unit (blockWidth 127*s)) (succ H) :=
    le_congr (congrAp2 powF (by change Γ ⊢[PRAAx] num 257*s ≐ succ (two*succ (num 127))*s; ipra_ring)
      (.eqRefl two)) (.eqRefl _) hH
  exact window_scaled_drop_bound_at 127 p J H L s h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorAbelWindow
