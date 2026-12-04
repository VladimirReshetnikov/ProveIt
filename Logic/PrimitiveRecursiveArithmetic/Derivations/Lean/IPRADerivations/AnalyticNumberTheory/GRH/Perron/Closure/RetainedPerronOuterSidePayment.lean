import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronOuterSideSum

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

private theorem near_height_cubic (P U : PTm n)
    (lower : Γ ⊢[PRAAx] le P U) (upper : Γ ⊢[PRAAx] le (two*U) (num 3*P)) :
    Γ ⊢[PRAAx] le (P*(P*P)+U*(U*U)) (two*P*(U*U)) := by
  let w := monus U P
  have u : Γ ⊢[PRAAx] U ≐ P+w := eq_add_of_le lower
  have sum : Γ ⊢[PRAAx] le (two*w+two*P) (P+two*P) :=
    le_congr ((congrMul (.eqRefl two) u).eqTrans (by ipra_ring)) (by ipra_ring) upper
  let d := monus P (two*w)
  let Q := two*w+d
  let V := Q+w
  have p : Γ ⊢[PRAAx] P ≐ Q := eq_add_of_le (le_of_add_le_add_right sum)
  have v : Γ ⊢[PRAAx] U ≐ V := u.eqTrans (congrAdd p (.eqRefl w))
  have surplus : Γ ⊢[PRAAx] le (Q*(Q*Q)+V*(V*V)) (two*Q*(V*V)) :=
    le_of_eq_add (d := w*(w*w+num 3*w*d+d*d)) (by dsimp only [Q,V]; ipra_ring)
  exact le_congr
    (congrAdd (congrMul p (congrMul p p)) (congrMul v (congrMul v v))).eqSymm
    (congrMul (congrMul (.eqRefl two) p) (congrMul v v)).eqSymm surplus

/-- The original three outer sides retain the same bound at a rational
height between M and M+1, on either closing chart and any refinement. -/
theorem outer_sides_marked_height_bound (C J M S₀ U A B N : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N)
    (lower : Γ ⊢[PRAAx] le (S₀*M) U) (upper : Γ ⊢[PRAAx] le U (S₀*succ M))
    (bot : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U A B N left false)
    (top : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U A B N left true)
    (far : Γ ⊢[PRAAx] verticalNumeratorCapWithDenominator C M S₀ U A B N left) :
    Γ ⊢[PRAAx] distanceBounded (closureOtherSides C M S₀ U A left) qzero (num 8*B) (M*N) := by
  let P := S₀*M
  let R := farAbscissa M left false
  let D := U*U
  let E := S₀*(M*R)
  let H := (M+two)*B*(S₀*S₀)
  let V := (two*U)*B
  have hm := le_trans Common.one_le_two hM
  have hp : Γ ⊢[PRAAx] le one P := positive_product _ _ hS₀ hm
  have hu := le_trans hp lower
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
  have range : Γ ⊢[PRAAx] le (two*U) (num 3*P) :=
    le_trans (mul_le_mul_left two upper)
      (le_congr (by ipra_ring) (by dsimp only [P]; ipra_ring)
        (mul_le_mul_left S₀ (add_le_add_left (two*M) hM)))
  have horizontal : Γ ⊢[PRAAx] le (H*M) (two*(B*(P*P))) :=
    le_congr (by dsimp only [H]; ipra_ring) (by dsimp only [P]; ipra_ring)
      (mul_le_mul_right (B*(S₀*S₀)*M) bwidth)
  have vertical : Γ ⊢[PRAAx] le (V*M*P) (num 4*(B*E)*U) :=
    le_congr (by dsimp only [V]; ipra_ring) (by dsimp only [E,P]; ipra_ring)
      (mul_le_mul_right (two*U*B*P) far_width)
  have sum : Γ ⊢[PRAAx] le (P*((two*H*E+V*D)*M)) ((num 4*B*E)*(P*(P*P)+U*(U*U))) :=
    le_congr (by ipra_ring) (by dsimp only [D]; ipra_ring)
      (add_le_add₂ (mul_le_mul_left (P*two*E) horizontal) (mul_le_mul_right D vertical))
  have cost : Γ ⊢[PRAAx] le ((two*H*E+V*D)*M) ((num 8*B)*(D*E)) :=
    Common.mul_cancel_le hp (le_trans sum
      (le_congr (.eqRefl _) (by dsimp only [D]; ipra_ring)
        (mul_le_mul_left (num 4*B*E) (near_height_cubic P U lower range))))
  have paid : Γ ⊢[PRAAx] le ((two*H*E+V*D)*(M*N)) ((num 8*B)*((D*E)*N)) :=
    le_congr (mul_assoc (two*H*E+V*D) M N) (mul_assoc (num 8*B) (D*E) N)
      (mul_le_mul_right N cost)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (positive_product _ _ hd he) hN)
    (positive_product _ _ hm hN) paid
    (closure_other_sides_bound_with_denominator C J M S₀ U A B N left hM hS₀ hu hA hN bot top far)

/-- At the original equal-height choice this keeps the same side payment. -/
theorem outer_sides_equal_height_bound_with_denominator (C J M S₀ A B N : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N)
    (bot : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ (S₀*M) A B N left false)
    (top : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ (S₀*M) A B N left true)
    (far : Γ ⊢[PRAAx] verticalNumeratorCapWithDenominator C M S₀ (S₀*M) A B N left) :
    Γ ⊢[PRAAx] distanceBounded (closureOtherSides C M S₀ (S₀*M) A left) qzero (num 8*B) (M*N) :=
  outer_sides_marked_height_bound C J M S₀ (S₀*M) A B N left hM hS₀ hA hN
    (le_refl _) (mul_le_mul_left S₀ (le_succ_self M)) bot top far

theorem outer_sides_equal_height_bound (C J M S₀ A B : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (bot : Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ (S₀*M) A B left false)
    (top : Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ (S₀*M) A B left true)
    (far : Γ ⊢[PRAAx] verticalNumeratorCap C M S₀ (S₀*M) A B left) :
    Γ ⊢[PRAAx] distanceBounded (closureOtherSides C M S₀ (S₀*M) A left) qzero (num 8*B) M :=
  distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
    (outer_sides_equal_height_bound_with_denominator C J M S₀ A B one left hM hS₀ hA (le_refl one) bot top far)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSidePayment
