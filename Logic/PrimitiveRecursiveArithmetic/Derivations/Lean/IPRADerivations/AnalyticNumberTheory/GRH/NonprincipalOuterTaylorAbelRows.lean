import IPRADerivations.AnalyticNumberTheory.GRH.GaussianAbelVariation
import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorDropVariation

/-!
# Report Taylor weight variation in the finite Abel row interface

The original scaled weights run over the positive summation indices.
Their consecutive differences are dominated by the computed residual
drops multiplied by the report's fixed variation factor.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorAbelRows

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerConstantName (mesh)
open GaussianAbelVariation (weightDifference)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds from_representation)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum sum_multiply)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qsub_congr)
open NonprincipalOuterExponentialStep (outerScale)
open NonprincipalOuterGainDrop (dropBody dropValue dropNumerator dropDenominator drop_den_positive sumDrop)
open NonprincipalOuterTaylorDropVariation (report_scaled_weight_drop_distance)
open NonprincipalTaylorWeightBounds (weight)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original weight multiplied by the report outer radius to its
Taylor degree. -/
def scaledWeight (p J j N : PTm n) : PTm n :=
  qmul (power (outerScale (pred (anchor J))) j) (weight p (anchor J) j N)

ipra_subst scaledWeight [NonprincipalOuterExponentialStep.outerScale,QuarticTaylorCoefficientProgram.subst_anchor]

/-- Shared logarithm clock, report center, and Taylor degree. -/
def weightData (p J j : PTm n) : PTm n := pairT p (pairT J j)

def weightBody : PTm 2 :=
  scaledWeight (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (succ (var 0))

/-- The Abel rows enumerate the original positive indices. -/
theorem weight_at (p J j i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (weightData p J j) ≐ scaledWeight p J j (succ i) := by
  have hp : Γ ⊢[PRAAx] fstT (weightData p J j) ≐ p := fst_pair _ _
  have h : Γ ⊢[PRAAx] sndT (weightData p J j) ≐ pairT J j := snd_pair _ _
  simp only [weightBody,inst2,subst_scaledWeight,subst_fstT,subst_sndT,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (scaledWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [hp,(congrFst h).eqTrans (fst_pair J j),(congrSnd h).eqTrans (snd_pair J j),.eqRefl _]

/-- The numerical factor is shared across all residual drop rows. -/
def dropScale (J : PTm n) : PTm n := radiusPoint (num 514*anchor J) one

def dropData (p J : PTm n) : PTm n := pairT (dropScale J) (pairT (mesh p) one)

abbrev scaledDropBody : PTm 2 := multiplyBody dropBody

ipra_subst weightData
ipra_subst dropScale [QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst dropData [GammaEulerConstantName.subst_mesh]

private theorem weight_difference_at (g : PTm 2) (i x : PTm n) :
    inst2 (weightDifference g) i x = qsub (inst2 g i x) (inst2 g (succ i) x) := by
  change Syn.subst ![i,x] (weightDifference g) = _
  simp only [weightDifference,subst_qsub,subst_inst2,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

theorem scaled_drop_at (p J i : PTm n) : Γ ⊢[PRAAx]
    inst2 scaledDropBody i (dropData p J) ≐ qmul (dropScale J) (dropValue (mesh p) (succ i)) := by
  refine (multiply_body_at dropBody (dropScale J) i (pairT (mesh p) one)).eqTrans ?_
  have step : Γ ⊢[PRAAx] dropValue (mesh p) (one+i) ≐ dropValue (mesh p) (succ i) := by
    ipra_congr (dropValue (var 0) (var 1) : PTm 2) with [.eqRefl _,by ipra_ring]
  exact GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
    ((NonprincipalOuterGainDrop.drop_at (mesh p) one i).eqTrans step)

/-- The row program shares the existing residual drop fold. -/
theorem scaled_drop_sum (p J L : PTm n) : Γ ⊢[PRAAx]
    sum scaledDropBody L (dropData p J) ≐ qmul (dropScale J) (sumDrop (mesh p) one L) :=
  sum_multiply dropBody (dropScale J) L (pairT (mesh p) one)

private theorem row_bound (p J j i : PTm n) :
    Γ ⊢[PRAAx] boundBy (inst2 (weightDifference weightBody) i (weightData p J j))
      (inst2 scaledDropBody i (dropData p J)) := by
  let Q := mesh p
  let N := succ i
  let A := num 514*anchor J*dropNumerator Q N
  let D := dropDenominator Q N
  let w := qsub (scaledWeight p J j N) (scaledWeight p J j (succ N))
  have hD : Γ ⊢[PRAAx] le one D := drop_den_positive Q N
  have h : Γ ⊢[PRAAx] boundBy w (radiusPoint A D) :=
    from_representation w (radiusPoint A D) A D hD (actual_positive_fraction A D hD)
      (radius_real_representation A D hD)
      (report_scaled_weight_drop_distance p N J j (Common.one_le_succ i))
  have he := (scaled_drop_at (Γ := Γ) p J i).eqTrans
    ((radius_multiply (num 514*anchor J) one (dropNumerator Q N) D (le_refl one) hD).eqTrans
      (radius_congr (.eqRefl A) (one_mul D)))
  rw [weight_difference_at]
  exact GaussianPositiveRadiusFiniteSum.bound_congr
    (qsub_congr (weight_at p J j i).eqSymm (weight_at p J j (succ i)).eqSymm) he.eqSymm h

/-- Every finite window of the literal outer-scaled weights supplies
the positive rational variation rows consumed by finite Abel summation. -/
theorem row_bounds (p J j L : PTm n) :
    Γ ⊢[PRAAx] rowBounds (weightDifference weightBody) scaledDropBody L (weightData p J j) (dropData p J) := by
  refine .allI (.impI ?_)
  simpa only [Syn.shift,subst_weightData,subst_dropData] using
    (row_bound (Γ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift)
      (Syn.shift p) (Syn.shift J) (Syn.shift j) (var 0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorAbelRows
