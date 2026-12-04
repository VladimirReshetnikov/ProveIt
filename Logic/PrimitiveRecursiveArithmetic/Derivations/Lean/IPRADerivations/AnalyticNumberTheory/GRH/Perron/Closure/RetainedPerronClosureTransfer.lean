import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureEdgeWindow
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaProductValue

/-! Transfer a signed physical closure estimate to the actual right window. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianEulerBetaProductValue (natural_point_lower)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (canonical qadd qadd_canonical qmul qzero positive_product)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub qsub_canonical)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_negative bounded_sum)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr qmul_zero_right)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianReconstructionRoots (distance_triangle distance_zero_iff)
open RetainedPerronClosureEdgeWindow
  (closureEdgeFold closureOtherSides closure_edge_orientation perron_edge_window_readback)
open RetainedPerronClosureFold (closureFold)
open RetainedPerronRightNumeratorWindow (rightNumeratorWindow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem shared_edge_canonical (C M S₀ U A : PTm n) (left : Bool) :
    Γ ⊢[PRAAx] canonical (closureEdgeFold C M S₀ U A left) := sum_canonical _ _ _

private theorem outer_sides_canonical (C M S₀ U A : PTm n) (left : Bool) :
    Γ ⊢[PRAAx] canonical (closureOtherSides C M S₀ U A left) := by
  cases left
  · exact qadd_canonical _ _
  · exact qsub_canonical _ _

private theorem apply_smoothing (C h J M S₀ H U A Y E D : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hh : Γ ⊢[PRAAx] le one h) (hU : Γ ⊢[PRAAx] le U (S₀*H)) (hD : Γ ⊢[PRAAx] le one D)
    (edge : Γ ⊢[PRAAx] distanceBounded (closureEdgeFold C M S₀ U A left) Y E D) :
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U))
      (qmul (reciprocal (naturalPoint h)) Y) E (h*D) := by
  have fac := inverse_bound _ _ _ hh (le_refl one) (natural_point_lower (Γ := Γ) h)
  exact distance_congr (perron_edge_window_readback C h J M S₀ H U A left hM hS₀ hA hh hU)
    (.eqRefl _) (one_mul E) (.eqRefl _) (distance_mul_left hh hD fac edge)

/-- The original right window read from the left closure. The outer-side
bound is evaluated on exactly the same numerator and refined grid. -/
theorem right_window_from_left_closure (C h J M S₀ H U A Y B D E T : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hh : Γ ⊢[PRAAx] le one h) (hU : Γ ⊢[PRAAx] le U (S₀*H))
    (hD : Γ ⊢[PRAAx] le one D) (hT : Γ ⊢[PRAAx] le one T)
    (sides : Γ ⊢[PRAAx] bounded (closureOtherSides C M S₀ U A true) B D)
    (wind : Γ ⊢[PRAAx] distanceBounded (closureFold C M S₀ U A true) Y E T) :
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U))
      (qmul (reciprocal (naturalPoint h)) Y) (B*T+E*D) (h*(D*T)) := by
  let e := closureEdgeFold C M S₀ U A true
  let w := closureFold C M S₀ U A true
  let o := closureOtherSides C M S₀ U A true
  have split : Γ ⊢[PRAAx] w ≐ qadd o e := closure_edge_orientation C M S₀ U A true
  have read : Γ ⊢[PRAAx] qsub w e ≐ o :=
    (qsub_congr (split.eqTrans (qadd_commutative o e)) (.eqRefl e)).eqTrans
      (qadd_sub_cancel e o (outer_sides_canonical C M S₀ U A true))
  have toward : Γ ⊢[PRAAx] distanceBounded w e B D :=
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) sides
  exact apply_smoothing C h J M S₀ H U A Y (B*T+E*D) (D*T) true hM hS₀ hA hh hU
    (positive_product _ _ hD hT)
    (distance_triangle e w Y B D E T hD hT (distance_symmetric _ _ _ _ hD toward) wind)

/-- The original right window read from the right closure with its
opposite orientation. Both errors refer to the selected physical mesh. -/
theorem right_window_from_right_closure (C h J M S₀ H U A B D E T : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hh : Γ ⊢[PRAAx] le one h) (hU : Γ ⊢[PRAAx] le U (S₀*H))
    (hD : Γ ⊢[PRAAx] le one D) (hT : Γ ⊢[PRAAx] le one T)
    (sides : Γ ⊢[PRAAx] bounded (closureOtherSides C M S₀ U A false) B D)
    (wind : Γ ⊢[PRAAx] distanceBounded (closureFold C M S₀ U A false) qzero E T) :
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U)) qzero
      (B*T+E*D) (h*(D*T)) := by
  let e := closureEdgeFold C M S₀ U A false
  let w := closureFold C M S₀ U A false
  let o := closureOtherSides C M S₀ U A false
  have split : Γ ⊢[PRAAx] w ≐ qsub o e := closure_edge_orientation C M S₀ U A false
  have addEdge : Γ ⊢[PRAAx] qadd w e ≐ o :=
    (GaussianRationalSyntheticDivision.qadd_congr split (.eqRefl e)).eqTrans
      ((qadd_commutative (qsub o e) e).eqTrans
        (GaussianRationalLinearProduct.add_sub_right e o (outer_sides_canonical C M S₀ U A false)))
  have read : Γ ⊢[PRAAx] qsub o w ≐ e :=
    (qsub_congr addEdge.eqSymm (.eqRefl w)).eqTrans
      (qadd_sub_cancel w e (shared_edge_canonical C M S₀ U A false))
  have wBound : Γ ⊢[PRAAx] bounded w E T := (distance_zero_iff w E T hT).iffMp wind
  have eBound : Γ ⊢[PRAAx] bounded e (B*T+E*D) (D*T) :=
    bound_congr read (.eqRefl _) (.eqRefl _)
      (bounded_sum o (qnegative w) B D E T hD hT sides (bounded_negative w E T hT wBound))
  have hDT := positive_product _ _ hD hT
  have result := apply_smoothing C h J M S₀ H U A qzero (B*T+E*D) (D*T) false hM hS₀ hA hh hU hDT
    ((distance_zero_iff _ _ _ hDT).iffMpr eBound)
  exact distance_congr (.eqRefl _) (qmul_zero_right _) (.eqRefl _) (.eqRefl _) result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureTransfer
