import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronRationalWinding

/-! One literal physical right mesh for both choices of Perron closure. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronCommonClosureMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (rawDen raw_den_positive)
open RetainedPerronRationalWinding (chartRefinement chartPole)
open RetainedPerronTwoPoleWinding (commonPoleMesh)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def poleScale (J M S₀ U : PTm n) (left : Bool) : PTm n :=
  rawDen (chartPole J M S₀ U left true)*rawDen (chartPole J M S₀ U left false)

/-- Before refining one chart for its own pole denominators, pay the
positive denominator factor from the other closure. -/
def commonChartInput (J M S₀ U F : PTm n) (left : Bool) : PTm n :=
  F*poleScale J M S₀ U (if left then false else true)

/-- Both affine charts refine the original physical denominator by this
same factor, independent of which side the scalar cutoff selects. -/
def commonClosureRefinement (J M S₀ U F : PTm n) : PTm n :=
  F*(poleScale J M S₀ U true * poleScale J M S₀ U false)

theorem common_chart_input_later (J M S₀ U F : PTm n) (left : Bool) :
    Γ ⊢[PRAAx] le F (commonChartInput J M S₀ U F left) := by
  have hp : Γ ⊢[PRAAx] le one (poleScale J M S₀ U (if left then false else true)) :=
    positive_product _ _ (raw_den_positive _) (raw_den_positive _)
  exact le_congr (Common.mul_one_right F) (.eqRefl _) (mul_le_mul_left F hp)

/-- The paid winding constructors now use the identical refinement for
either closing side. In particular the physical denominator and the
selected-height numerator can be shared across the whole Euler fold. -/
theorem chart_refinement_eq_common (J M S₀ U F : PTm n) (left : Bool) :
    Γ ⊢[PRAAx] chartRefinement J M S₀ U (commonChartInput J M S₀ U F left) left ≐
      commonClosureRefinement J M S₀ U F := by
  cases left <;> simp only [chartRefinement,commonChartInput,commonClosureRefinement,commonPoleMesh,poleScale,Bool.false_eq_true,if_true,if_false] <;>
    ipra_ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronCommonClosureMesh
