import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureClearance

/-! The physical denominator margins of the horizontal and far
vertical Perron sides on the exact rational closure grid. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSideGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (qadd qmul ofGaussian ofGaussian_represents positive_product)
open GaussianRationalMetric (qsub)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalNaturalScale (naturalPoint)
open ComplexLogarithmRemainder (normSq normSq_code)
open RetainedHorizontalContourGeometry (point centered rowCount)
open RetainedPerronRationalWinding (chartDilation chartDenominator chartLeft chartPole chartPoleNumerator
  chart_pole_affine_index chart_mesh_factorization)
open RetainedPerronRegularChartBuffer (physicalArgument)
open RetainedPerronClosureCells (closure_physical_displacement)
open RetainedPerronClosureClearance (chart_dilation_positive refined_chart_bounds)
open RetainedPerronAffinePoleRows (poleDisplacementNumerator chart_query_displacement cancel_chart_dilation)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "ι" t:max => Groth.ι (Q.mk Γ t)

/-- The far side is the left edge of the left closure and the right edge
of the right closure. -/
def farVertex (M S₀ A : PTm n) (left : Bool) : PTm n :=
  let L := A*chartLeft M S₀
  let Q := A*chartDenominator M S₀ left
  if left then L else L+rowCount Q L

/-- The absolute real coordinate of the two physical pole differences
at the far vertical side. -/
def farAbscissa (M : PTm n) (left atZero : Bool) : PTm n :=
  if atZero then M else if left then pred M else succ M

/-- The original rational physical denominator is A*S₀, on both sides
of each physical pole. -/
theorem physical_displacement_at (J M S₀ U A x j : PTm n) (left atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A) :
    let Q := A*chartDenominator M S₀ left
    let z := physicalArgument M (point x Q j (A*U)) left
    Γ ⊢[PRAAx] (if atZero then z else qadd z qone) ≐
      ofGaussian (poleDisplacementNumerator M S₀ U A x j left atZero) (A*S₀) := by
  let Q := A*chartDenominator M S₀ left
  let P := A*S₀
  let K := chartDilation M left
  let G := poleDisplacementNumerator M S₀ U A x j left atZero
  have hk := chart_dilation_positive M left hM
  have hS := positive_product _ _ hS₀ hk
  have hP := positive_product _ _ hA hS₀
  have eq := chart_mesh_factorization (Γ := Γ) M S₀ A left
  have rep : Γ ⊢[PRAAx] ofGaussian G Q ≐ ofGaussian G (K*P) := by
    ipra_congr (ofGaussian (var 0) (var 1) : PTm 2) with [.eqRefl G,eq]
  exact (closure_physical_displacement J M S₀ U A x j left atZero hM hS₀ hk hA).eqTrans
    ((qmul_congr (.eqRefl (naturalPoint K)) (chart_query_displacement J M S₀ U A x j left atZero hS hA)).eqTrans
      ((qmul_congr (.eqRefl _) rep).eqTrans (cancel_chart_dilation G P K hP hk)))

private theorem horizontal_pole_lower (J M S₀ U A x : PTm n) (left top atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A) :
    let Q := A*chartDenominator M S₀ left
    let V := A*U
    let j := if top then zero+two*V else zero
    let z := physicalArgument M (point x Q j V) left
    Γ ⊢[PRAAx] lower (if atZero then z else qadd z qone) V (A*S₀) := by
  let P := A*S₀
  let V := A*U
  let j := if top then zero+two*V else zero
  let G := poleDisplacementNumerator M S₀ U A x j left atZero
  let X := ad x (A*chartPoleNumerator M S₀ left atZero)
  have hp := positive_product _ _ hA hS₀
  have norm : Γ ⊢[PRAAx] normSq G ≐ X*X+V*V := by
    have re := sq_nat (Γ := Γ) (⟨x,A*chartPoleNumerator M S₀ left atZero⟩ : ZT n)
    simp only [ZT.toZ_sq] at re
    apply deriveNat
    dsimp only [G,poleDisplacementNumerator]
    rw [normSq_code,re,Q.mk_add,map_add]
    cases top <;> simp only [j,V,Bool.false_eq_true,if_false,if_true,ZT.toZ,X] <;> ipra_simps <;> ring
  have b : Γ ⊢[PRAAx] lower (ofGaussian G P) V P :=
    lower_from_representation _ G P V P hp hp (ofGaussian_represents G P hp)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (P*P)
        (le_congr (.eqRefl _) norm.eqSymm (le_add_left (V*V) (X*X)))))
  exact lower_congr (physical_displacement_at J M S₀ U A x j left atZero hM hS₀ hA).eqSymm
    (.eqRefl _) (.eqRefl _) b

/-- On either horizontal side, the physical kernel z(z+1) has modulus
at least (U/S₀)². The proof retains the exact refined numerators. -/
theorem horizontal_kernel_lower (J M S₀ U A x : PTm n) (left top : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A) :
    let Q := A*chartDenominator M S₀ left
    let P := A*S₀
    let V := A*U
    let j := if top then zero+two*V else zero
    let z := physicalArgument M (point x Q j V) left
    Γ ⊢[PRAAx] lower (qmul z (qadd z qone)) (V*V) (P*P) := by
  let Q := A*chartDenominator M S₀ left
  let P := A*S₀
  let V := A*U
  let j := if top then zero+two*V else zero
  let z := physicalArgument M (point x Q j V) left
  have hp := positive_product _ _ hA hS₀
  exact product_lower z (qadd z qone) V P V P hp hp
    (horizontal_pole_lower J M S₀ U A x left top true hM hS₀ hA)
    (horizontal_pole_lower J M S₀ U A x left top false hM hS₀ hA)

private theorem far_pole_index (M S₀ A : PTm n) (left atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A) :
    let x := farVertex M S₀ A left
    let R := A*chartPoleNumerator M S₀ left atZero
    Γ ⊢[PRAAx] (if left then R else x) ≐ (if left then x else R)+farAbscissa M left atZero*(A*S₀) := by
  cases left
  · let Q := A*chartDenominator M S₀ false
    let L := A*chartLeft M S₀
    have grid := refined_chart_bounds M S₀ zero A zero false hM hS₀ hA (zero_le _)
    have end_eq : Γ ⊢[PRAAx] L+rowCount Q L ≐ two*Q := (eq_add_of_le grid.andE₂.andE₁).eqSymm
    refine end_eq.eqTrans ?_
    have base := natEq (chart_pole_affine_index (Γ := Γ) M S₀ false atZero hM)
    change Γ ⊢[PRAAx] two*Q ≐ A*chartPoleNumerator M S₀ false atZero+farAbscissa M false atZero*(A*S₀)
    cases atZero <;> apply deriveNat
    all_goals
      simp only [Q,farAbscissa,RetainedPerronRationalWinding.poleOffset,Bool.false_eq_true,if_true,if_false] at *
      ipra_simps
      linear_combination -(ι A)*base
  · cases atZero
    · change Γ ⊢[PRAAx] A*(S₀*((M+two)+pred M)) ≐ A*(S₀*(M+two))+pred M*(A*S₀)
      ipra_ring
    · change Γ ⊢[PRAAx] A*(S₀*((M+two)+M)) ≐ A*(S₀*(M+two))+M*(A*S₀)
      ipra_ring

theorem far_abscissa_positive (M : PTm n) (left atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) : Γ ⊢[PRAAx] le one (farAbscissa M left atZero) := by
  cases atZero
  · cases left
    · exact Common.one_le_succ M
    · exact Order.le_of_lt_succ (le_congr (.eqRefl two) (Common.pos_of_two_le hM) hM)
  · exact le_trans Common.one_le_two hM

private theorem vertical_pole_lower (J M S₀ U A j : PTm n) (left atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A) :
    let Q := A*chartDenominator M S₀ left
    let z := physicalArgument M (point (farVertex M S₀ A left) Q j (A*U)) left
    Γ ⊢[PRAAx] lower (if atZero then z else qadd z qone) (farAbscissa M left atZero) one := by
  let P := A*S₀
  let x := farVertex M S₀ A left
  let X := farAbscissa M left atZero*P
  let Y := ad j (A*U)
  let G := poleDisplacementNumerator M S₀ U A x j left atZero
  have hp := positive_product _ _ hA hS₀
  have norm : Γ ⊢[PRAAx] normSq G ≐ X*X+Y*Y := by
    have im := sq_nat (Γ := Γ) (⟨j,A*U⟩ : ZT n)
    simp only [ZT.toZ_sq] at im
    have loc := natEq (far_pole_index (Γ := Γ) M S₀ A left atZero hM hS₀ hA)
    apply deriveNat
    dsimp only [G,poleDisplacementNumerator]
    rw [normSq_code,im,Q.mk_add,map_add]
    cases left <;>
      simp only [ZT.toZ,Bool.false_eq_true,if_false,if_true] at *
    all_goals
      rw [loc]
      dsimp only [X,Y,P,x]
      ipra_simps
      ring
  have b : Γ ⊢[PRAAx] lower (ofGaussian G P) (farAbscissa M left atZero) one :=
    lower_from_representation _ G P _ one hp (le_refl one) (ofGaussian_represents G P hp)
      (le_congr (by dsimp only [X]; ipra_ring) (by ipra_ring)
        (le_congr (.eqRefl _) norm.eqSymm (le_add_right (X*X) (Y*Y))))
  exact lower_congr (physical_displacement_at J M S₀ U A x j left atZero hM hS₀ hA).eqSymm
    (.eqRefl _) (.eqRefl _) b

/-- The far vertical side has modulus at least M(M−1) on the left
closure and M(M+1) on the right closure, before inversion. -/
theorem vertical_kernel_lower (J M S₀ U A j : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A) :
    let Q := A*chartDenominator M S₀ left
    let z := physicalArgument M (point (farVertex M S₀ A left) Q j (A*U)) left
    Γ ⊢[PRAAx] lower (qmul z (qadd z qone)) (M*farAbscissa M left false) one := by
  let Q := A*chartDenominator M S₀ left
  let z := physicalArgument M (point (farVertex M S₀ A left) Q j (A*U)) left
  exact lower_congr (.eqRefl _) (.eqRefl _) (one_mul one)
    (product_lower z (qadd z qone) M one (farAbscissa M left false) one (le_refl one) (le_refl one)
      (vertical_pole_lower J M S₀ U A j left true hM hS₀ hA)
      (vertical_pole_lower J M S₀ U A j left false hM hS₀ hA))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSideGeometry
