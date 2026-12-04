import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorCutoffTail
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterTablePrecision

/-!
# Cauchy comparison of the original scheduled nonprincipal coefficients

Refine the two finite folds to common samplers, then compare their actual
cutoffs. The resulting bound holds at every degree and retained index.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCoefficientCauchy

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open NonprincipalTaylorCoefficientProgram (coefficient data body cutoff valuePrecision)
open NonprincipalExponentCoefficient (valueTable scheduledExponentCoefficient)
open QuarticTaylorCoefficientProgram (anchor logStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem cutoff_mono (q J s t : PTm k) (h : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (cutoff q J s) (cutoff q J t) := by
  exact mul_le_mul_left q (mul_le_mul_left (anchor J+one)
    (pw_le_pw_exp (le_succ_self one)
      (le_congr (succ_eq_add_one s).eqSymm (succ_eq_add_one t).eqSymm (add_le_add_right one h))))

theorem cutoff_dyadic_lower (q J s v : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] le v s) : Γ ⊢[PRAAx] le (unit v) (cutoff q J s) := by
  have a : Γ ⊢[PRAAx] le one (anchor J+one) := le_add_left one _
  have h : Γ ⊢[PRAAx] le (unit v) (unit (succ s)) :=
    pw_le_pw_exp (le_succ_self one) (le_trans hs (le_succ_self s))
  have h₁ := le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right (unit (succ s)) a)
  have h₂ := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right ((anchor J+one)*unit (succ s)) hq)
  exact le_trans h (le_trans h₁ h₂)

/-- The explicit comparison constant for the two sampler changes
and the cutoff difference. -/
def cauchyBudget : PTm k := (two*pw (num 3) (num 8)+productBudget)+
  (pw (num 3) (num 8)+(two*pw (num 3) (num 8)+productBudget))

/-- Every two original scheduled observations satisfy the stated Cauchy
comparison at a uniform precision, in the object theory. -/
theorem scheduled_coefficient_cauchy (q b J s t j v : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : Γ ⊢[PRAAx] le (phasePrecisionFloor v) s) (hst : Γ ⊢[PRAAx] le s t) :
    let T := entry (block q) b
    Γ ⊢[PRAAx] distanceBounded
      (scheduledExponentCoefficient (sndT T) q (fstT T) J t j)
      (scheduledExponentCoefficient (sndT T) q (fstT T) J s j) cauchyBudget (unit v) := by
  let T := entry (block q) b
  let N := cutoff q J s
  let M := cutoff q J t
  let L := monus M N
  let p := valuePrecision q J s j+valuePrecision q J t j
  let z := logStage N j s+logStage M j t
  let C := valueTable (sndT T) q (fstT T) p
  let D := unit v
  let R : PTm k := pw (num 3) (num 8)
  let B : PTm k := two*R+productBudget
  have hD : Γ ⊢[PRAAx] le one D := unit_positive v
  have hvs : Γ ⊢[PRAAx] le v s := le_trans (le_add_right v (num 526)) hs
  have dN : Γ ⊢[PRAAx] le D N := cutoff_dyadic_lower q J s v (Common.one_le_of_pos hq) hvs
  have hN : Γ ⊢[PRAAx] le one N := le_trans hD dN
  have width : Γ ⊢[PRAAx] M ≐ N+L := eq_add_of_le (cutoff_mono q J s t hst)
  have readWidth : Γ ⊢[PRAAx] coefficient C M z q (anchor J) j ≐
      coefficient C (N+L) z q (anchor J) j :=
    GaussianRationalFiniteSum.sum_index_congr body width (.eqRefl (data C z q (anchor J) j))
  have tail : Γ ⊢[PRAAx] distanceBounded (coefficient C M z q (anchor J) j)
      (coefficient C N z q (anchor J) j) R D :=
    distance_congr readWidth.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_den hD dN
        (NonprincipalTaylorCutoffTail.retained_cutoff_distance q b N L p z J j hq hb hN))
  have first := RetainedCharacterTablePrecision.scheduled_coefficient_refinement q b J s j p z v
    hq hb hs (le_add_right (valuePrecision q J s j) (valuePrecision q J t j))
    (le_add_right (logStage N j s) (logStage M j t))
  have second := RetainedCharacterTablePrecision.scheduled_coefficient_refinement q b J t j p z v
    hq hb (le_trans hs hst) (le_add_left (valuePrecision q J t j) (valuePrecision q J s j))
    (le_add_left (logStage M j t) (logStage N j s))
  exact distance_triangle_same _ _ _ B (R+B) D hD
    (distance_symmetric _ _ _ _ hD second)
    (distance_triangle_same _ _ _ R B D hD tail first)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCoefficientCauchy
