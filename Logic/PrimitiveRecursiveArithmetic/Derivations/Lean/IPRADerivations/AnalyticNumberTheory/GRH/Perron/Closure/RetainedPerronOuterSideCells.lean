import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronOuterSideGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureFold

/-! Exact weighted modulus budgets for the original closure cells,
conditional on a bound for the common numerator at the same point. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSideCells

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul qmul_canonical evaluate ofGaussian ofGaussian_represents positive_product)
open GaussianRationalSyntheticDivision (qone qmul_congr qsub_congr)
open GaussianRationalMetric (bounded distanceBounded bounded_of_same_denominator)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product)
open GaussianRationalLowerBounds (lower inverse_bound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianReciprocalHorner (qmul_associative qadd_commutative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReconstruction (qsub_zero_right)
open ComplexLogarithmRemainder (code normSq normSq_code)
open RetainedHorizontalContourGeometry (point)
open RetainedInteriorWeightedPole (horizontalStep)
open RetainedRightContourRootSum (contourStep)
open RetainedPerronRationalWinding (chartDilation chartDenominator chart_mesh_factorization)
open RetainedPerronRegularChartBuffer (physicalArgument)
open RetainedPerronAffinePoleRows (cancel_chart_dilation)
open RetainedPerronClosureClearance (chart_dilation_positive)
open RetainedPerronClosureCells (closureCell)
open RetainedPerronClosureFold (rowF closureData closure_row_at)
open RetainedPerronOuterSideGeometry (farVertex farAbscissa far_abscissa_positive
  horizontal_kernel_lower vertical_kernel_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The common Horner numerator at the actual physical query. -/
def sideNumerator (C M S₀ U A x j : PTm n) (left : Bool) : PTm n :=
  evaluate C (physicalArgument M (point x (A*chartDenominator M S₀ left) j (A*U)) left)

private def differential (S : PTm n) (horizontal : Bool) : PTm n :=
  if horizontal then horizontalStep S else contourStep S

private def differentialNumerator (horizontal : Bool) : PTm n :=
  if horizontal then code (ZT.ofNat one) (⟨zero,zero⟩ : ZT n) else ComplexPhase.numerator one zero

private theorem differential_rep (S : PTm n) (horizontal : Bool) :
    differential S horizontal = ofGaussian (differentialNumerator horizontal) S := by
  cases horizontal <;> rfl

private theorem differential_bound (S : PTm n) (horizontal : Bool) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (differential S horizontal) one S := by
  rw [differential_rep]
  have e : Γ ⊢[PRAAx] normSq (differentialNumerator horizontal) ≐ one := by
    cases horizontal <;> apply deriveNat
    all_goals
      simp only [differentialNumerator,ComplexPhase.numerator,Bool.false_eq_true,if_true,if_false,
        normSq_code,ZT.toZ_ofNat]
      simp only [ZT.toZ]
      ipra_simps
      ring
  exact bounded_of_same_denominator hS (ofGaussian_represents _ _ hS)
    (le_congr e.eqSymm (one_mul one).eqSymm (le_refl one))

private theorem cell_bound (C M S₀ U A x j B N D E : PTm n) (left horizontal : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hnum : Γ ⊢[PRAAx] bounded (sideNumerator C M S₀ U A x j left) B N)
    (hden : let Q := A*chartDenominator M S₀ left
      let z := physicalArgument M (point x Q j (A*U)) left
      Γ ⊢[PRAAx] lower (qmul z (qadd z qone)) D E) :
    let Q := A*chartDenominator M S₀ left
    let P := A*S₀
    Γ ⊢[PRAAx] distanceBounded (closureCell C M (point x Q j (A*U)) (differential Q horizontal) left)
      qzero (B*E) ((P*D)*N) := by
  let Q := A*chartDenominator M S₀ left
  let P := A*S₀
  let K := chartDilation M left
  let w := point x Q j (A*U)
  let z := physicalArgument M w left
  let k := naturalPoint K
  let d := differential Q horizontal
  let e := differential P horizontal
  let φ := evaluate C z
  let y := reciprocal (qmul z (qadd z qone))
  have hp := positive_product _ _ hA hS₀
  have hk := chart_dilation_positive M left hM
  have step : Γ ⊢[PRAAx] qmul d k ≐ e := by
    dsimp only [d,e]
    rw [differential_rep Q,differential_rep P]
    let g := differentialNumerator (n := n) horizontal
    have qp : Γ ⊢[PRAAx] ofGaussian g Q ≐ ofGaussian g (K*P) := by
      ipra_congr (ofGaussian (var 0) (var 1) : PTm 2) with [.eqRefl g,chart_mesh_factorization M S₀ A left]
    exact (qmul_commutative (ofGaussian g Q) k).eqTrans
      ((qmul_congr (.eqRefl k) qp).eqTrans (cancel_chart_dilation g P K hp hk))
  have value : Γ ⊢[PRAAx] closureCell C M w d left ≐ qmul e (qmul φ y) :=
    (qmul_associative d k (qmul φ y)).eqSymm.eqTrans (qmul_congr step (.eqRefl _))
  have m : Γ ⊢[PRAAx] bounded (qmul e (qmul φ y)) (B*E) ((P*D)*N) :=
    bound_congr (.eqRefl _) (one_mul _) (by ipra_ring)
      (bounded_product e (qmul φ y) one P (B*E) (N*D) hp (positive_product _ _ hN hD)
        (differential_bound P horizontal hp)
        (bounded_product φ y B N E D hN hD hnum (inverse_bound _ D E hD hE hden)))
  exact bound_congr ((qsub_zero_right _ (qmul_canonical _ _)).eqTrans value).eqSymm (.eqRefl _) (.eqRefl _) m

/-- Per-cell horizontal budget at the original selected rational
height. Each physical differential is exactly 1/(A*S₀). -/
theorem horizontal_cell_bound_with_denominator (C J M S₀ U A x B N : PTm n) (left top : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hU : Γ ⊢[PRAAx] le one U) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N)
    (hnum : let j := if top then zero+two*(A*U) else zero
      Γ ⊢[PRAAx] bounded (sideNumerator C M S₀ U A x j left) B N) :
    let Q := A*chartDenominator M S₀ left
    let P := A*S₀
    let V := A*U
    let j := if top then zero+two*V else zero
    Γ ⊢[PRAAx] distanceBounded (ap3 (rowF left true) x j (closureData C M Q V)) qzero (B*P) ((V*V)*N) := by
  let Q := A*chartDenominator M S₀ left
  let P := A*S₀
  let V := A*U
  let j := if top then zero+two*V else zero
  have hp := positive_product _ _ hA hS₀
  have hv := positive_product _ _ hA hU
  have hPP := positive_product _ _ hp hp
  have hVV := positive_product _ _ hv hv
  have b := cell_bound C M S₀ U A x j B N (V*V) (P*P) left true hM hS₀ hA hN hVV hPP hnum
    (horizontal_kernel_lower J M S₀ U A x left top hM hS₀ hA)
  exact bound_congr (qsub_congr (closure_row_at C M Q V x j left true).eqSymm (.eqRefl _)) (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (positive_product _ _ (positive_product _ _ hp hVV) hN) (positive_product _ _ hVV hN)
      (le_of_eq_add (d := zero) (by dsimp only [P,V]; ipra_ring)) b)

theorem horizontal_cell_bound (C J M S₀ U A x B : PTm n) (left top : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hU : Γ ⊢[PRAAx] le one U) (hA : Γ ⊢[PRAAx] le one A)
    (hnum : let j := if top then zero+two*(A*U) else zero
      Γ ⊢[PRAAx] bounded (sideNumerator C M S₀ U A x j left) B one) :
    let Q := A*chartDenominator M S₀ left
    let P := A*S₀
    let V := A*U
    let j := if top then zero+two*V else zero
    Γ ⊢[PRAAx] distanceBounded (ap3 (rowF left true) x j (closureData C M Q V)) qzero (B*P) (V*V) :=
  distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
    (horizontal_cell_bound_with_denominator C J M S₀ U A x B one left top hM hS₀ hU hA (le_refl one) hnum)

/-- Per-cell far-vertical budget, with the actual two physical real
denominator margins at ±M and ±M+1. -/
theorem vertical_cell_bound_with_denominator (C J M S₀ U A j B N : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N)
    (hnum : Γ ⊢[PRAAx] bounded (sideNumerator C M S₀ U A (farVertex M S₀ A left) j left) B N) :
    let Q := A*chartDenominator M S₀ left
    let P := A*S₀
    let V := A*U
    let x := farVertex M S₀ A left
    Γ ⊢[PRAAx] distanceBounded (ap3 (rowF left false) j x (closureData C M Q V))
      qzero B ((P*(M*farAbscissa M left false))*N) := by
  let Q := A*chartDenominator M S₀ left
  let P := A*S₀
  let V := A*U
  let x := farVertex M S₀ A left
  let D := M*farAbscissa M left false
  have hD := positive_product _ _ (le_trans Common.one_le_two hM) (far_abscissa_positive M left false hM)
  have b := cell_bound C M S₀ U A x j B N D one left false hM hS₀ hA hN hD (le_refl _) hnum
    (vertical_kernel_lower J M S₀ U A j left hM hS₀ hA)
  exact bound_congr (qsub_congr (closure_row_at C M Q V j x left false).eqSymm (.eqRefl _))
    (Common.mul_one_right _) (.eqRefl _) b

theorem vertical_cell_bound (C J M S₀ U A j B : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hnum : Γ ⊢[PRAAx] bounded (sideNumerator C M S₀ U A (farVertex M S₀ A left) j left) B one) :
    let Q := A*chartDenominator M S₀ left
    let P := A*S₀
    let V := A*U
    let x := farVertex M S₀ A left
    Γ ⊢[PRAAx] distanceBounded (ap3 (rowF left false) j x (closureData C M Q V))
      qzero B (P*(M*farAbscissa M left false)) :=
  distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
    (vertical_cell_bound_with_denominator C J M S₀ U A j B one left hM hS₀ hA (le_refl one) hnum)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSideCells
