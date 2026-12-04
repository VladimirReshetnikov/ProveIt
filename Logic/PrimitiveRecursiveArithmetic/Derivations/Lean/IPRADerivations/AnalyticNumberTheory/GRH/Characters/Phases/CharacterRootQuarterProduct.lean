import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootWrappedProduct
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic

/-! Compare a literal root with the fourth power of its quarter-angle sample. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootQuarterProduct

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget rootSample_product_nonwrapped_of_order)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalReciprocal (bounded_product_one)
open GaussianRationalDistanceOrder (distance_triangle_same distance_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fourthPower (z : PTm n) : PTm n := qmul (qmul z z) (qmul z z)

def fourthPowerBudget : PTm n :=
  let M := pw (num 3) (num 8)
  productBudget*(M*M+M+one)

/-- Two literal scalar products identify the fourth power with the
original root, using an exact common-factor phase rescaling. -/
theorem quarter_root_distance (p h r t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (fourthPower (rootSample p (num 4*h) r))
      (rootSample p h r) fourthPowerBudget (pw two t) := by
  let E := num 4*h
  let z := rootSample p E r
  let u := rootSample p E (r+r)
  let M : PTm n := pw (num 3) (num 8)
  let D := pw two t
  have hfour : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ hfour hh
  have hD : Γ ⊢[PRAAx] le one D := GaussianCoefficientNameBounds.unit_positive t
  have small : Γ ⊢[PRAAx] le r E := le_trans hr
    (le_of_eq_add (d := num 3*h) (by dsimp only [E]; ipra_ring))
  have double : Γ ⊢[PRAAx] le (r+r) E := le_trans (add_le_add₂ hr hr)
    (le_of_eq_add (d := two*h) (by dsimp only [E]; ipra_ring))
  have first := rootSample_product_nonwrapped_of_order p E r r t hE small small hp
  have second := rootSample_product_nonwrapped_of_order p E (r+r) (r+r) t hE double double hp
  have bounds := root_sample_bounded p E r hE small
  have fourth := GaussianNameArithmetic.product_distance (qmul z z) u (qmul z z) u
    productBudget productBudget D (M*M) M hD first first
    (bounded_product_one bounds bounds) (root_sample_bounded p E (r+r) hE double)
  have equality : Γ ⊢[PRAAx] rootSample p E ((r+r)+(r+r)) ≐ rootSample p E (num 4*r) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with
      [.eqRefl p,.eqRefl E,by ipra_ring] using [subst_rootSample]
  exact distance_congr (.eqRefl _) (equality.eqTrans (rootSample_scale_order p h r (num 4) hh hfour))
    (by unfold fourthPowerBudget; dsimp only [M]; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ (qmul u u) _ _ _ D hD fourth second)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootQuarterProduct
