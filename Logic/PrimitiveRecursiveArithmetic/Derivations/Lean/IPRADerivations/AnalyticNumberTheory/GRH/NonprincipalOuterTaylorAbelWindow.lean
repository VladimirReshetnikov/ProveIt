import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorAbelRows
import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalOuterGainDyadicRate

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
open NonprincipalOuterGainDrop (dropBody dropValue sumDrop)
open NonprincipalOuterTaylorAbelRows
  (weightBody weightData scaledWeight scaledDropBody dropScale dropData scaled_drop_at)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev windowWeightBody : PTm 2 := offB weightBody

def windowWeightData (p J j H : PTm n) : PTm n := pairT H (weightData p J j)

def windowDropData (p J H : PTm n) : PTm n := pairT (dropScale J) (pairT (mesh p) (succ H))

ipra_subst windowWeightData [NonprincipalOuterTaylorAbelRows.subst_weightData]
ipra_subst windowDropData [NonprincipalOuterTaylorAbelRows.subst_dropScale, GammaEulerConstantName.subst_mesh]

theorem window_weight_at (p J j H i : PTm n) :
    Γ ⊢[PRAAx] inst2 windowWeightBody i (windowWeightData p J j H) ≐ scaledWeight p J j (succ (H+i)) :=
  (offset_at weightBody H i (weightData p J j)).eqTrans (NonprincipalOuterTaylorAbelRows.weight_at p J j (H+i))

theorem window_drop_at (p J H i : PTm n) :
    Γ ⊢[PRAAx] inst2 scaledDropBody i (windowDropData p J H) ≐ qmul (dropScale J) (dropValue (mesh p) (succ (H+i))) := by
  have e : Γ ⊢[PRAAx] dropValue (mesh p) (succ H+i) ≐ dropValue (mesh p) (succ (H+i)) := by
    ipra_congr (dropValue (var 0) (var 1) : PTm 2) with [.eqRefl _,by ipra_ring]
  exact (multiply_body_at dropBody (dropScale J) i (pairT (mesh p) (succ H))).eqTrans
    (qmul_congr (.eqRefl _) ((NonprincipalOuterGainDrop.drop_at (mesh p) (succ H) i).eqTrans e))

private theorem window_row (p J j H L i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] GaussianPositiveRadiusFiniteSum.boundBy
      (inst2 (weightDifference windowWeightBody) i (windowWeightData p J j H))
      (inst2 scaledDropBody i (windowDropData p J H)) := by
  let w := weightData p J j
  let d := dropData p J
  have ahead : Γ ⊢[PRAAx] lt (H+i) (H+L) :=
    le_congr (add_succ H i) (.eqRefl _) (add_le_add_left H hi)
  have h := row_at _ _ _ _ _ (H+i) (NonprincipalOuterTaylorAbelRows.row_bounds p J j (H+L)) ahead
  have e : Γ ⊢[PRAAx] inst2 (weightDifference windowWeightBody) i (windowWeightData p J j H) ≐
      inst2 (weightDifference weightBody) (H+i) w := by
    rw [GaussianAbelVariation.weight_at,GaussianAbelVariation.weight_at]
    exact qsub_congr (offset_at weightBody H i w)
      ((offset_at weightBody H (succ i) w).eqTrans (congrInst2 weightBody (add_succ H i) (.eqRefl w)))
  have r : Γ ⊢[PRAAx] inst2 scaledDropBody i (windowDropData p J H) ≐ inst2 scaledDropBody (H+i) d :=
    (window_drop_at p J H i).eqTrans (scaled_drop_at p J (H+i)).eqSymm
  exact GaussianPositiveRadiusFiniteSum.bound_congr e.eqSymm r.eqSymm h

theorem window_row_bounds (p J j H L : PTm n) :
    Γ ⊢[PRAAx] rowBounds (weightDifference windowWeightBody) scaledDropBody L
      (windowWeightData p J j H) (windowDropData p J H) := by
  refine .allI (.impI ?_)
  simpa only [Syn.shift,subst_windowWeightData,subst_windowDropData] using
    (window_row (Γ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift)
      (Syn.shift p) (Syn.shift J) (Syn.shift j) (Syn.shift H) (Syn.shift L) (var 0) Prf.hyp0)

theorem window_scaled_drop_sum (p J H L : PTm n) :
    Γ ⊢[PRAAx] sum scaledDropBody L (windowDropData p J H) ≐
      qmul (dropScale J) (sumDrop (mesh p) (succ H) L) :=
  sum_multiply dropBody (dropScale J) L (pairT (mesh p) (succ H))

/-- The entire positive variation budget of any later window is
at most the existing report constant times the requested dyadic unit. -/
theorem window_scaled_drop_bound (p J H L s : PTm n)
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) (succ H)) :
    Γ ⊢[PRAAx] bounded (sum scaledDropBody L (windowDropData p J H)) (num 514*anchor J) (unit s) :=
  bound_congr (window_scaled_drop_sum p J H L).eqSymm (Common.mul_one_right _) (.eqRefl _)
    (bounded_product_one_left (unit_positive s)
      (GaussianDominantPairAlgebra.radius_bounded (num 514*anchor J) one (le_refl one))
      (NonprincipalOuterGainDyadicRate.sum_drop_dyadic_bound (mesh p) s (succ H) L (mesh_positive p) hH))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorAbelWindow
