import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealKernelPrecision

/-! # Exact rational radius of the original physical rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectanglePhysicalBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)
open ComplexLogarithmRemainder (code normSq normSq_code)
open GaussianRationalHorner (ofGaussian_represents)
open GaussianRationalMetric (bounded bounded_of_cleared)
open RetainedHorizontalContourGeometry (point)
open RetainedRealKernelPrecision (point_real_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ordinate_cap (j U : PTm n) (hj : Γ ⊢[PRAAx] le j (two*U)) :
    Γ ⊢[PRAAx] le (ad U j) U :=
  ad_le_of (le_add_left U j) (le_congr (.eqRefl _) (by ipra_ring) hj)

/-- The actual physical code has Euclidean radius at most its cleared
coordinate sum. -/
theorem point_radius (x S a b V : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (h : Γ ⊢[PRAAx] le (x+ad b a) (V*S)) :
    Γ ⊢[PRAAx] bounded (point x S a b) V one := by
  let A := code (ZT.ofNat x) (⟨a,b⟩ : ZT n)
  let d := ad b a
  have eq : Γ ⊢[PRAAx] normSq A ≐ x*x+d*d := by
    apply deriveNat
    dsimp only [A]
    rw [normSq_code,ZT.toZ_ofNat]
    have dy := sq_nat (Γ := Γ) (⟨a,b⟩ : ZT n)
    rw [ZT.toZ_sq] at dy
    rw [dy]
    simp only [d,Q.mk_mul,Q.mk_add,map_mul,map_add]
    ring
  have sq : Γ ⊢[PRAAx] le (x*x+d*d) ((x+d)*(x+d)) :=
    le_of_eq_add (d := two*x*d) (by ipra_ring)
  have bound := le_trans sq (Common.mul_le_mul h h)
  exact bounded_of_cleared (point x S a b) A S V one hS (le_refl _) (ofGaussian_represents A S hS)
    (le_congr ((by ipra_ring : Γ ⊢[PRAAx] one*one*normSq A ≐ normSq A).eqTrans eq).eqSymm (by ipra_ring) bound)

/-- The same radius works on the four original closed sides, including
their endpoints, and on the interior when its coordinate lies in the box. -/
theorem box_radius (x S j U H : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S))
    (hj : Γ ⊢[PRAAx] le j (two*U)) (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] bounded (point x S j U) (H+two) one :=
  point_radius x S j U (H+two) hS (le_congr (.eqRefl _) (by ipra_ring)
    (add_le_add₂ hx (le_trans (ordinate_cap j U hj) hU)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectanglePhysicalBounds
