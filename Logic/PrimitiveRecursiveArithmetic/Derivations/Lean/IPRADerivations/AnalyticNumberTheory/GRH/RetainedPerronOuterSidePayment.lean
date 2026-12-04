import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronOuterSideSum

/-! A common height and width choice for the scalar Perron tails. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSidePayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open RetainedPerronOuterSideGeometry (farAbscissa far_abscissa_positive)
open RetainedPerronWindingGeometry (right_closing_width)
open RetainedPerronOuterSideSum (horizontalNumeratorCap verticalNumeratorCap
  horizontalNumeratorCapWithDenominator verticalNumeratorCapWithDenominator closure_other_sides_bound_with_denominator)
open RetainedPerronClosureEdgeWindow (closureOtherSides)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- With height M on either closing chart, the original other three
sides are bounded by 8B/(M*N), uniformly in the common refinement. -/
theorem outer_sides_equal_height_bound_with_denominator (C J M S₀ A B N : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N)
    (bot : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ (S₀*M) A B N left false)
    (top : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ (S₀*M) A B N left true)
    (far : Γ ⊢[PRAAx] verticalNumeratorCapWithDenominator C M S₀ (S₀*M) A B N left) :
    Γ ⊢[PRAAx] distanceBounded (closureOtherSides C M S₀ (S₀*M) A left) qzero (num 8*B) (M*N) := by
  let U := S₀*M
  let R := farAbscissa M left false
  let D := U*U
  let E := S₀*(M*R)
  let H := (M+two)*B*(S₀*S₀)
  let V := (two*U)*B
  have hm := le_trans Common.one_le_two hM
  have hu := positive_product _ _ hS₀ hm
  have hd := positive_product _ _ hu hu
  have hr := far_abscissa_positive M left false hM
  have he := positive_product _ _ hS₀ (positive_product _ _ hm hr)
  have bwidth := right_closing_width M hM
  have far_width : Γ ⊢[PRAAx] le M (two*R) := by
    cases left
    · change Γ ⊢[PRAAx] le M (two*succ M)
      exact le_trans (le_succ_self M) (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (succ M) (succ M)))
    · change Γ ⊢[PRAAx] le M (two*pred M)
      have m : Γ ⊢[PRAAx] pred M+one ≐ M := (succ_eq_add_one (pred M)).eqSymm.eqTrans (Common.pos_of_two_le hM).eqSymm
      exact le_congr m (by ipra_ring) (add_le_add_left (pred M) (show Γ ⊢[PRAAx] le one (pred M) from hr))
  have horizontal : Γ ⊢[PRAAx] le (H*M) (two*(B*D)) :=
    le_congr (by dsimp only [H]; ipra_ring) (by dsimp only [D,U]; ipra_ring)
      (mul_le_mul_right (B*(S₀*S₀)*M) bwidth)
  have vertical : Γ ⊢[PRAAx] le (V*M) (num 4*(B*E)) :=
    le_congr (by dsimp only [V,U]; ipra_ring) (by dsimp only [E,U]; ipra_ring)
      (mul_le_mul_right (two*U*B) far_width)
  have cost : Γ ⊢[PRAAx] le ((two*H*E+V*D)*M) ((num 8*B)*(D*E)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add₂ (mul_le_mul_left (two*E) horizontal) (mul_le_mul_right D vertical))
  have paid : Γ ⊢[PRAAx] le ((two*H*E+V*D)*(M*N)) ((num 8*B)*((D*E)*N)) :=
    le_congr (mul_assoc (two*H*E+V*D) M N) (mul_assoc (num 8*B) (D*E) N)
      (mul_le_mul_right N cost)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (positive_product _ _ hd he) hN)
    (positive_product _ _ hm hN) paid
    (closure_other_sides_bound_with_denominator C J M S₀ U A B N left hM hS₀ hu hA hN bot top far)

theorem outer_sides_equal_height_bound (C J M S₀ A B : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (bot : Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ (S₀*M) A B left false)
    (top : Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ (S₀*M) A B left true)
    (far : Γ ⊢[PRAAx] verticalNumeratorCap C M S₀ (S₀*M) A B left) :
    Γ ⊢[PRAAx] distanceBounded (closureOtherSides C M S₀ (S₀*M) A left) qzero (num 8*B) M :=
  distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
    (outer_sides_equal_height_bound_with_denominator C J M S₀ A B one left hM hS₀ hA (le_refl one) bot top far)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSidePayment
