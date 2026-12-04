import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureCells

/-! Separation of both physical Perron poles from the literal refined
rectangular boundaries at height U/S₀. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureClearance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (ofGaussian ofGaussian_represents positive_product)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation)
open GaussianRationalMetric (qsub)
open ComplexLogarithmRemainder (code normSq normSq_code)
open RetainedPerronRationalWinding (chartDilation chartDenominator chartLeft chartPole chartPoleNumerator)
open RetainedPerronWindingGeometry (closingScale poleNumerator left_closing_pole_indices right_closing_pole_index
  right_closing_width)
open RetainedPerronAffinePoleRows (poleDisplacementNumerator chart_query_displacement)
open RetainedHorizontalContourGeometry (centered rowCount)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ad_one_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] le one (ad a b) := by
  have diff : Γ ⊢[PRAAx] le (one+a) (monus b a+a) :=
    le_congr (by ipra_ring) ((eq_add_of_le (le_of_lt h)).eqTrans (add_comm _ _)) h
  exact le_trans (le_of_add_le_add_right diff) (le_add_left _ _)

private theorem ad_one_of_reverse_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] le one (ad a b) :=
  le_congr (.eqRefl _) (add_comm _ _) (ad_one_of_lt h)

theorem chart_dilation_positive (M : PTm n) (left : Bool) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] le one (chartDilation M left) := by
  have pos := le_trans Common.one_le_two hM
  cases left
  · exact pos
  · exact le_trans pos (le_add_right M two)

private theorem chart_width (M S₀ : PTm n) (left : Bool) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] le (chartLeft M S₀) (two*chartDenominator M S₀ left) := by
  cases left
  · change Γ ⊢[PRAAx] le (S₀*closingScale M) (two*(S₀*M))
    exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left S₀ (right_closing_width M hM))
  · change Γ ⊢[PRAAx] le (S₀*closingScale M) (two*(S₀*closingScale M))
    exact le_congr (.eqRefl _) (by ipra_ring) (le_add_right (S₀*closingScale M) (S₀*closingScale M))

/-- Bounds on the exact grid scale and horizontal extent for the
regular-polynomial quadrature on either affine chart. -/
theorem refined_chart_bounds (M S₀ U A H : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) :
    let S := A*chartDenominator M S₀ left
    let L := A*chartLeft M S₀
    Γ ⊢[PRAAx] le one S ⋏ le L (two*S) ⋏ le S (num 4*L) ⋏ le (A*U) (S*H) := by
  let S := A*chartDenominator M S₀ left
  let L := A*chartLeft M S₀
  have kd := chart_dilation_positive M left hM
  have qs := positive_product _ _ hA (positive_product _ _ hS₀ kd)
  have w : Γ ⊢[PRAAx] le L (two*S) :=
    le_congr (.eqRefl _) (by dsimp only [S]; ipra_ring) (mul_le_mul_left A (chart_width M S₀ left hM))
  have sl : Γ ⊢[PRAAx] le S L := by
    cases left
    · exact mul_le_mul_left A (mul_le_mul_left S₀ (le_add_right M two))
    · exact le_refl _
  have l4 : Γ ⊢[PRAAx] le L (num 4*L) :=
    le_congr (.eqRefl _) (by ipra_ring) (le_add_right L (num 3*L))
  have base : Γ ⊢[PRAAx] le (A*S₀) S :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left A (mul_le_mul_left S₀ kd))
  have ht : Γ ⊢[PRAAx] le (A*U) (S*H) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left A hU)) (mul_le_mul_right H base)
  exact .andI qs (.andI w (.andI (le_trans sl l4) ht))

private theorem pole_gap_lower (J M S₀ U A x j : PTm n) (left atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (gap : Γ ⊢[PRAAx] le one (ad x (A*chartPoleNumerator M S₀ left atZero)) ⋎
      le one (ad j (A*U))) :
    let S := A*chartDenominator M S₀ left
    Γ ⊢[PRAAx] lower (qsub (centered J x S j (A*U)) (chartPole J M S₀ U left atZero)) one S := by
  let S := A*chartDenominator M S₀ left
  let G := poleDisplacementNumerator M S₀ U A x j left atZero
  let X := ad x (A*chartPoleNumerator M S₀ left atZero)
  let Y := ad j (A*U)
  have hS := positive_product _ _ hS₀ (chart_dilation_positive M left hM)
  have hQ := positive_product _ _ hA hS
  have norm : Γ ⊢[PRAAx] normSq G ≐ X*X+Y*Y := by
    have r := sq_nat (Γ := Γ) (⟨x,A*chartPoleNumerator M S₀ left atZero⟩ : ZT n)
    have i := sq_nat (Γ := Γ) (⟨j,A*U⟩ : ZT n)
    simp only [ZT.toZ_sq] at r i
    apply deriveNat
    dsimp only [G,poleDisplacementNumerator,X,Y]
    rw [normSq_code,r,i,Q.mk_add,map_add]
  have pos : Γ ⊢[PRAAx] le one (X*X+Y*Y) := by
    refine .orE gap ?_ ?_
    · exact le_trans (Common.one_le_mul X X Prf.hyp0 Prf.hyp0) (le_add_right _ _)
    · exact le_trans (Common.one_le_mul Y Y Prf.hyp0 Prf.hyp0) (le_add_left _ _)
  have bound : Γ ⊢[PRAAx] lower (ofGaussian G S) one S :=
    lower_from_representation _ G S one S hQ hQ (ofGaussian_represents G S hQ)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (S*S) (le_congr (.eqRefl _) norm.eqSymm pos)))
  exact lower_congr (chart_query_displacement J M S₀ U A x j left atZero hS hA).eqSymm
    (.eqRefl _) (.eqRefl _) bound

/-- No pole lies on either horizontal side of the literal selected
chart. Its distance is at least one unit of that chart mesh. -/
theorem horizontal_pole_clearance (J M S₀ U A x : PTm n) (left top atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hU : Γ ⊢[PRAAx] le one U) (hA : Γ ⊢[PRAAx] le one A) :
    let S := A*chartDenominator M S₀ left
    let j := if top then zero+two*(A*U) else zero
    Γ ⊢[PRAAx] lower (qsub (centered J x S j (A*U)) (chartPole J M S₀ U left atZero)) one S := by
  let H := A*U
  have hH : Γ ⊢[PRAAx] le one H := positive_product _ _ hA hU
  apply pole_gap_lower J M S₀ U A x _ left atZero hM hS₀ hA
  apply Prf.orI₂
  cases top
  · exact ad_one_of_lt (show Γ ⊢[PRAAx] lt zero H from hH)
  · apply ad_one_of_reverse_lt (a := zero+two*H) (b := H)
    exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left H hH)

/-- No pole lies on either vertical side of the literal selected
chart. Its distance is at least one unit of that chart mesh. -/
theorem vertical_pole_clearance (J M S₀ U A j : PTm n) (left right atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A) :
    let S := A*chartDenominator M S₀ left
    let L := A*chartLeft M S₀
    let x := if right then L+rowCount S L else L
    Γ ⊢[PRAAx] lower (qsub (centered J x S j (A*U)) (chartPole J M S₀ U left atZero)) one S := by
  let S := A*chartDenominator M S₀ left
  let L := A*chartLeft M S₀
  let X := A*chartPoleNumerator M S₀ left atZero
  have w : Γ ⊢[PRAAx] le L (two*S) :=
    le_congr (.eqRefl _) (by dsimp only [S]; ipra_ring) (mul_le_mul_left A (chart_width M S₀ left hM))
  have end_eq : Γ ⊢[PRAAx] L+rowCount S L ≐ two*S := (eq_add_of_le w).eqSymm
  have noLeft : Γ ⊢[PRAAx] le one (ad L X) := by
    cases left
    · exact ad_one_of_reverse_lt (Order.mul_lt_mul_left hA
        (Order.mul_lt_mul_left hS₀ (right_closing_pole_index M atZero hM)))
    · exact ad_one_of_lt (Order.mul_lt_mul_left hA
        (Order.mul_lt_mul_left hS₀ (left_closing_pole_indices M atZero hM).andE₁))
  have extended : Γ ⊢[PRAAx] lt X (two*S) := by
    cases left
    · exact le_trans (Order.mul_lt_mul_left hA (Order.mul_lt_mul_left hS₀ (right_closing_pole_index M atZero hM))) w
    · have h := Order.mul_lt_mul_left hA (Order.mul_lt_mul_left hS₀ (left_closing_pole_indices M atZero hM).andE₂)
      refine lt_congr (.eqRefl _) ?_ h
      change Γ ⊢[PRAAx] A*(S₀*(two*closingScale M)) ≐ two*(A*(S₀*closingScale M))
      ipra_ring
  apply pole_gap_lower J M S₀ U A _ j left atZero hM hS₀ hA
  apply Prf.orI₁
  cases right
  · exact noLeft
  · exact ad_one_of_reverse_lt (lt_congr (.eqRefl _) end_eq.eqSymm extended)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureClearance
