import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianAbelVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterTaylorDropVariation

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
open NonprincipalOuterExponentialStep (outerScale outerScaleAt)
open NonprincipalOuterGainDrop (dropBody dropBodyAt dropValue dropValueAt dropNumeratorAt dropDenominatorAt
  drop_den_positive_at sumDrop sumDropAt)
open NonprincipalOuterGainDyadicRate (blockWidth)
open NonprincipalOuterTaylorDropVariation (report_scaled_weight_drop_distance_at)
open NonprincipalTaylorWeightBounds (weight)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numeral giving the two residual contributions to variation. -/
def dropFactor (f : ℕ) : PTm n := num (4*f+6)

private theorem drop_factor_eq (f : ℕ) : Γ ⊢[PRAAx] dropFactor f ≐ two*blockWidth f := by
  change Γ ⊢[PRAAx] num (4*f+6) ≐ two*succ (two*succ (num f))
  apply deriveNat
  simp only [LeanProofs.IPRA.Q.mk_num,LeanProofs.IPRA.Q.mk_succ,LeanProofs.IPRA.Q.mk_mul,
    map_add,map_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Q.mk_zero,map_zero]
  ipra_simps
  simp only [map_ofNat]
  ring

/-- The original weight multiplied by the report outer radius to its
Taylor degree. -/
def scaledWeightAt (f : ℕ) (p J j N : PTm n) : PTm n :=
  qmul (power (outerScaleAt (num f) (pred (anchor J))) j) (weight p (anchor J) j N)

ipra_subst scaledWeightAt [NonprincipalOuterExponentialStep.outerScaleAt,PTm.subst_num,QuarticTaylorCoefficientProgram.subst_anchor]

/-- Shared logarithm clock, report center, and Taylor degree. -/
def weightData (p J j : PTm n) : PTm n := pairT p (pairT J j)

def weightBodyAt (f : ℕ) : PTm 2 :=
  scaledWeightAt f (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (succ (var 0))

/-- The Abel rows enumerate the original positive indices. -/
theorem weight_at_at (f : ℕ) (p J j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightBodyAt f) i (weightData p J j) ≐ scaledWeightAt f p J j (succ i) := by
  have hp : Γ ⊢[PRAAx] fstT (weightData p J j) ≐ p := fst_pair _ _
  have h : Γ ⊢[PRAAx] sndT (weightData p J j) ≐ pairT J j := snd_pair _ _
  simp only [weightBodyAt,inst2,subst_scaledWeightAt,subst_fstT,subst_sndT,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (scaledWeightAt f (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [hp,(congrFst h).eqTrans (fst_pair J j),(congrSnd h).eqTrans (snd_pair J j),.eqRefl _]

/-- The numerical factor is shared across all residual drop rows. -/
def dropScaleAt (f : ℕ) (J : PTm n) : PTm n := radiusPoint (dropFactor f*anchor J) one

def dropDataAt (f : ℕ) (p J : PTm n) : PTm n := pairT (dropScaleAt f J) (pairT (mesh p) one)

abbrev scaledDropBodyAt (f : ℕ) : PTm 2 := multiplyBody (dropBodyAt f)

ipra_subst weightData
ipra_subst dropScaleAt [dropFactor,PTm.subst_num,QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst dropDataAt [GammaEulerConstantName.subst_mesh]

private theorem weight_difference_at (g : PTm 2) (i x : PTm n) :
    inst2 (weightDifference g) i x = qsub (inst2 g i x) (inst2 g (succ i) x) := by
  change Syn.subst ![i,x] (weightDifference g) = _
  simp only [weightDifference,subst_qsub,subst_inst2,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

theorem scaled_drop_at_at (f : ℕ) (p J i : PTm n) : Γ ⊢[PRAAx]
    inst2 (scaledDropBodyAt f) i (dropDataAt f p J) ≐ qmul (dropScaleAt f J) (dropValueAt f (mesh p) (succ i)) := by
  refine (multiply_body_at (dropBodyAt f) (dropScaleAt f J) i (pairT (mesh p) one)).eqTrans ?_
  have step : Γ ⊢[PRAAx] dropValueAt f (mesh p) (one+i) ≐ dropValueAt f (mesh p) (succ i) := by
    ipra_congr (dropValueAt f (var 0) (var 1) : PTm 2) with [.eqRefl _,by ipra_ring]
  exact GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
    ((NonprincipalOuterGainDrop.drop_at_at f (mesh p) one i).eqTrans step)

/-- The row program shares the existing residual drop fold. -/
theorem scaled_drop_sum_at (f : ℕ) (p J L : PTm n) : Γ ⊢[PRAAx]
    sum (scaledDropBodyAt f) L (dropDataAt f p J) ≐ qmul (dropScaleAt f J) (sumDropAt f (mesh p) one L) :=
  sum_multiply (dropBodyAt f) (dropScaleAt f J) L (pairT (mesh p) one)

private theorem row_bound_at (f : ℕ) (p J j i : PTm n) :
    Γ ⊢[PRAAx] boundBy (inst2 (weightDifference (weightBodyAt f)) i (weightData p J j))
      (inst2 (scaledDropBodyAt f) i (dropDataAt f p J)) := by
  let Q := mesh p
  let N := succ i
  let A := dropFactor f*anchor J*dropNumeratorAt f Q N
  let D := dropDenominatorAt f Q N
  let w := qsub (scaledWeightAt f p J j N) (scaledWeightAt f p J j (succ N))
  have hD : Γ ⊢[PRAAx] le one D := drop_den_positive_at f Q N
  have h : Γ ⊢[PRAAx] boundBy w (radiusPoint A D) :=
    from_representation w (radiusPoint A D) A D hD (actual_positive_fraction A D hD)
      (radius_real_representation A D hD)
      (GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _)
        (congrMul (congrMul (drop_factor_eq f).eqSymm (.eqRefl _)) (.eqRefl _)) (.eqRefl _)
        (report_scaled_weight_drop_distance_at f p N J j (Common.one_le_succ i)))
  have he := (scaled_drop_at_at (Γ := Γ) f p J i).eqTrans
    ((radius_multiply (dropFactor f*anchor J) one (dropNumeratorAt f Q N) D (le_refl one) hD).eqTrans
      (radius_congr (.eqRefl A) (one_mul D)))
  rw [weight_difference_at]
  exact GaussianPositiveRadiusFiniteSum.bound_congr
    (qsub_congr (weight_at_at f p J j i).eqSymm (weight_at_at f p J j (succ i)).eqSymm) he.eqSymm h

/-- Every finite window of the literal outer-scaled weights supplies
the positive rational variation rows consumed by finite Abel summation. -/
theorem row_bounds_at (f : ℕ) (p J j L : PTm n) :
    Γ ⊢[PRAAx] rowBounds (weightDifference (weightBodyAt f)) (scaledDropBodyAt f) L (weightData p J j) (dropDataAt f p J) := by
  refine .allI (.impI ?_)
  simpa only [Syn.shift,subst_weightData,subst_dropDataAt] using
    (row_bound_at f (Γ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift)
      (Syn.shift p) (Syn.shift J) (Syn.shift j) (var 0))

def scaledWeight (p J j N : PTm n) : PTm n := scaledWeightAt 127 p J j N
ipra_subst scaledWeight [subst_scaledWeightAt]

def weightBody : PTm 2 := weightBodyAt 127

def dropScale (J : PTm n) : PTm n := dropScaleAt 127 J

def dropData (p J : PTm n) : PTm n := dropDataAt 127 p J

abbrev scaledDropBody : PTm 2 := scaledDropBodyAt 127

ipra_subst dropScale [subst_dropScaleAt]
ipra_subst dropData [subst_dropDataAt]

theorem weight_at (p J j i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (weightData p J j) ≐ scaledWeight p J j (succ i) :=
  weight_at_at 127 p J j i

theorem scaled_drop_at (p J i : PTm n) : Γ ⊢[PRAAx]
    inst2 scaledDropBody i (dropData p J) ≐ qmul (dropScale J) (dropValue (mesh p) (succ i)) :=
  scaled_drop_at_at 127 p J i

theorem scaled_drop_sum (p J L : PTm n) : Γ ⊢[PRAAx]
    sum scaledDropBody L (dropData p J) ≐ qmul (dropScale J) (sumDrop (mesh p) one L) :=
  scaled_drop_sum_at 127 p J L

theorem row_bounds (p J j L : PTm n) :
    Γ ⊢[PRAAx] rowBounds (weightDifference weightBody) scaledDropBody L (weightData p J j) (dropData p J) :=
  row_bounds_at 127 p J j L

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorAbelRows
