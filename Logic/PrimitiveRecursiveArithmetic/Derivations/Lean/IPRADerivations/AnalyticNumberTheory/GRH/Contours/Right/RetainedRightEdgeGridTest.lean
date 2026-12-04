import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightStripMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentRightBox

/-! # The actual retained report vertex test on the right edge -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightEdgeGridTest

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (qnormSq squaredTolerance squared_tolerance_represents comparison_of_cleared)
open GaussianRationalProductWitness (qnormSq_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalIntegerNormalization (normalize)
open GeneratedExponentTables (block count)
open GeneratedVertexNormSamples (values values_succ)
open PrincipalRightGridFormula (samplingPrecisionT denominatorT)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem threshold (D : PTm n) (hD : Γ ⊢[PRAAx] le (num 4) D) :
    Γ ⊢[PRAAx] rationalLE (squaredTolerance one D) (squaredTolerance one (num 4)) := by
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have hd := le_trans h4 hD
  exact comparison_of_cleared _ _ _ _ _ _ (positive_product _ _ hd hd) (positive_product _ _ h4 h4)
    (squared_tolerance_represents one D hd) (squared_tolerance_represents one (num 4) h4)
    (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left (one*one) (AnalyticNumberTheory.PhiLower.le_mul_mono hD hD)))

private theorem vertex_of_lower (q ordinal J k D S H i j : PTm n)
    (hD : Γ ⊢[PRAAx] le (num 4) D) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (lo : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower
      (entry (values q J k (centeredVertex J S H i j)) (succ ordinal)) one (num 4)) :
    let T := entry (block q) ordinal
    Γ ⊢[PRAAx] NonprincipalExponentRightBox.vertexGuard (sndT T) q (fstT T) J k D S H i j := by
  let z := centeredVertex J S H i j
  have hval := (values_succ q J k z ordinal ho).eqTrans (RetainedTaylorEvaluationName.scheduled_at q ordinal J k z)
  have hs : Γ ⊢[PRAAx] squaredTolerance one D ≐ normalize (ZT.ofNat one) (D*D) := by
    unfold squaredTolerance
    ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2)
      with [one_mul one,.eqRefl (D*D)] using [RationalIntegerNormalization.subst_normalize,ZT.subst,ZT.ofNat]
  exact rationalLE_congr hs (qnormSq_congr hval) (transitive (threshold D hD) lo)

/-- The original finite test passes at each right-edge row once its
literal array stage pays the fixed precision. -/
theorem right_edge_vertex (q ordinal J L H D j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hD : Γ ⊢[PRAAx] le (num 4) D)
    (hS : Γ ⊢[PRAAx] le one (denominatorT q L H D))
    (hj : Γ ⊢[PRAAx] le j (two*(denominatorT q L H D*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (num 7)) (samplingPrecisionT D)) :
    let T := entry (block q) ordinal
    let S := denominatorT q L H D
    Γ ⊢[PRAAx] NonprincipalExponentRightBox.vertexGuard (sndT T) q (fstT T) J
      (samplingPrecisionT D) D S H (num 4*S) j := by
  let k := samplingPrecisionT D
  let S := denominatorT q L H D
  have lo := RetainedTaylorRightEdgeMargin.stored_lower (num 7) q ordinal J k S H j
    hq ho hS hj hJ (le_refl _) hk
  exact vertex_of_lower q ordinal J k D S H (num 4*S) j hD ho lo

/-- The original retained vertex test passes throughout the right strip
when the literal grid stage pays the fixed Taylor precision. -/
theorem right_strip_vertex (q ordinal J L H D i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hD : Γ ⊢[PRAAx] le (num 4) D) (hS : Γ ⊢[PRAAx] le one (denominatorT q L H D))
    (hleft : Γ ⊢[PRAAx] le (two*denominatorT q L H D) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*denominatorT q L H D))
    (hj : Γ ⊢[PRAAx] le j (two*(denominatorT q L H D*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (num 8)) (samplingPrecisionT D)) :
    let T := entry (block q) ordinal
    Γ ⊢[PRAAx] NonprincipalExponentRightBox.vertexGuard (sndT T) q (fstT T) J
      (samplingPrecisionT D) D (denominatorT q L H D) H i j :=
  vertex_of_lower q ordinal J (samplingPrecisionT D) D (denominatorT q L H D) H i j hD ho
    (RetainedTaylorRightStripMargin.stored_lower (num 8) q ordinal J (samplingPrecisionT D) (denominatorT q L H D) H i j
      hq ho hS hleft hright hj hJ (le_refl _) hk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightEdgeGridTest
