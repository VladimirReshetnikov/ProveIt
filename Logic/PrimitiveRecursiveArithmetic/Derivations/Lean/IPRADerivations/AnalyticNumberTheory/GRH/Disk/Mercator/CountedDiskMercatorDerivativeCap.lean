import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskLogDerivativeCap

/-! # Derivative cap for a finite affine logarithm deficit -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorDerivativeCap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical evaluate qzero)
open GaussianRationalMetric (bounded qnormSq)
open GaussianEuclideanDistanceName (fraction)
open GaussianBalancedRadiusSyntax (unit)
open CountedDiskMercatorDeficit (deficit degree charge deficit_length deficit_center deficit_nonnegative charge_upper)
open CountedDiskMercatorSum (slopesBounded subst_slopesBounded)
open CountedDiskAffineLogFold (product)
open RetainedHorizontalLogDerivativePolynomial (derivative)
open RetainedHorizontalSelectedDiskLogDerivativeCap
  (boundaryNonnegative nonnegative_boundary_table_of_circle derivative_cap_of_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def affineCircleCap (S N B : PTm n) : Fm PTm n := .all
  ((canonical (var 0) ⋏ qnormSq (var 0) ≐ fraction one one) ⟶
    bounded (product (Syn.shift S) (Syn.shift N) (var 0)) (unit (Syn.shift B)) one)

ipra_subst affineCircleCap [Syn.subst_shift, Syn.shift_subst]

theorem derivative_cap (S N D B z k : PTm n) (hD : Γ ⊢[PRAAx] le two D)
    (hS : Γ ⊢[PRAAx] slopesBounded S N D) (hcap : Γ ⊢[PRAAx] affineCircleCap S N B)
    (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20)) :
    Γ ⊢[PRAAx] bounded (derivative (deficit S N D B) (degree N D B) z)
      (one+num 800*succ (succ B)) one := by
  have read : Γ ⊢[PRAAx] fstT (evaluate (deficit S N D B) qzero) ≐
      RationalArithmetic.recode (charge N D B) :=
    (congrFst (deficit_center S N D B)).eqTrans (fst_pair _ _)
  have center : Γ ⊢[PRAAx] RationalArgmin.rationalLE (fstT (evaluate (deficit S N D B) qzero))
      (fraction (succ B) one) :=
    RationalArgmin.rationalLE_congr read.eqSymm (.eqRefl _)
      (RationalArgmin.transitive (RationalArgmin.eq_le (RationalArithmetic.recode_equal (charge N D B)))
        (charge_upper N D B))
  have boundary : Γ ⊢[PRAAx] boundaryNonnegative (deficit S N D B) := by
    refine .allI (.impI ?_)
    let ξ : PTm (n+1) := var 0
    let Δ := (canonical ξ ⋏ qnormSq ξ ≐ fraction one one) :: Γ.map Fm.shift
    let A := Syn.shift S
    let K := Syn.shift N
    let E := Syn.shift D
    let b := Syn.shift B
    have strict : Δ ⊢[PRAAx] le two E := by
      simpa only [Δ, ξ, E, Fm.shift, Syn.shift, subst_le, PTm.subst_succ, PTm.subst_zero] using hD.shift.wk
    have slopes : Δ ⊢[PRAAx] slopesBounded A K E := by
      simpa only [A, K, E, Fm.shift, Syn.shift, subst_slopesBounded] using hS.shift.wk
    have source : Δ ⊢[PRAAx] affineCircleCap A K b := by
      simpa only [A, K, b, Fm.shift, Syn.shift, subst_affineCircleCap] using hcap.shift.wk
    have applyCap : Δ ⊢[PRAAx] (canonical ξ ⋏ qnormSq ξ ≐ fraction one one) ⟶
        bounded (product A K ξ) (unit b) one := by
      simpa [affineCircleCap] using source.allE ξ
    have u : Δ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one := Prf.hyp0
    simpa only [A, K, E, b, ξ, Δ, Syn.shift, CountedDiskMercatorDeficit.subst_deficit] using
      deficit_nonnegative A K E b ξ strict slopes (GaussianRationalPowerAlgebra.unit_bounded ξ u.andE₂)
        (applyCap.impE u)
  exact derivative_cap_of_rows _ _ B z k (deficit_length S N D B) center
    (nonnegative_boundary_table_of_circle _ _ _ boundary) hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorDerivativeCap
