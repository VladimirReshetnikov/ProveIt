import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureFold
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronRightNumeratorCells

/-! Exact readback of the shared Perron edge of either rational closure
in the original normalized physical mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureEdge

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul evaluate ofGaussian qmul_canonical positive_product)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_one)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalInverseQuadraticAlgebra (cancel_nested_product)
open GaussianRationalLowerBounds (lower lower_congr reciprocal_identity_of_lower)
open GaussianEulerBetaProductValue (natural_point_lower)
open RetainedPerronClosureFold (rowF closureData closure_row_at)
open RetainedPerronClosureCells (closureCell closure_physical_displacement)
open RetainedPerronClosureClearance (chart_dilation_positive)
open RetainedPerronRegularChartBuffer (physicalArgument)
open RetainedPerronRationalWinding (chartDilation chartPole chartDenominator chartLeft chart_mesh_factorization)
open RetainedPerronAffinePoleRows (perronEdgeNumerator poleDisplacementNumerator perron_edge_displacement
  cancel_chart_dilation chart_query_displacement)
open RetainedHorizontalContourGeometry (point centered rowCount)
open RetainedRightContourRootSum (rightPoint contourStep kernelDenominator kernel_denominator_lower)
open RetainedPerronRightNumeratorCells (rightNumeratorCell)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The shared Perron line is the positively oriented right edge in
the left closure and the negatively oriented left edge in the right closure.
The compiled segment itself uses upward cells in both cases. -/
def perronEdgeVertex (M S₀ A : PTm n) (left : Bool) : PTm n :=
  let L := A*chartLeft M S₀
  let S := A*chartDenominator M S₀ left
  if left then L+rowCount S L else L

private theorem edge_vertex_index (M S₀ A : PTm n) (left : Bool) :
    Γ ⊢[PRAAx] perronEdgeVertex M S₀ A left ≐ perronEdgeNumerator M S₀ A left := by
  cases left
  · exact .eqRefl _
  · let S := A*chartDenominator M S₀ true
    have wide : Γ ⊢[PRAAx] le S (two*S) :=
      le_congr (.eqRefl _) (by ipra_ring) (le_add_right S S)
    change Γ ⊢[PRAAx] S+rowCount S S ≐ A*(two*chartDenominator M S₀ true)
    exact (eq_add_of_le wide).eqSymm.eqTrans (by dsimp only [S]; ipra_ring)

private theorem product_reciprocal (a b : PTm n)
    (ia : Γ ⊢[PRAAx] qmul a (reciprocal a) ≐ qone)
    (ib : Γ ⊢[PRAAx] qmul b (reciprocal b) ≐ qone)
    (iab : Γ ⊢[PRAAx] qmul (qmul a b) (reciprocal (qmul a b)) ≐ qone) :
    Γ ⊢[PRAAx] qmul (reciprocal a) (reciprocal b) ≐ reciprocal (qmul a b) := by
  let v := qmul (reciprocal a) (reciprocal b)
  let w := qmul a b
  let r := reciprocal w
  have wv : Γ ⊢[PRAAx] qmul w v ≐ qone :=
    (qmul_shuffle a b (reciprocal a) (reciprocal b)).eqTrans
      ((qmul_congr ia ib).eqTrans (qmul_one_right qone GaussianRationalSyntheticDivision.qone_canonical))
  exact (qmul_one_right v (qmul_canonical _ _)).eqSymm.eqTrans
    ((qmul_congr (.eqRefl v) iab.eqSymm).eqTrans
      (cancel_nested_product v w r (reciprocal_canonical _) ((qmul_commutative v w).eqTrans wv)))

private theorem kernel_reciprocal_scale (h P H i : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hP : Γ ⊢[PRAAx] le one P) :
    let w := rightPoint P H i
    Γ ⊢[PRAAx] qmul (reciprocal (naturalPoint h)) (reciprocal (qmul w (qadd w qone))) ≐
      reciprocal (kernelDenominator h P H i) := by
  let w := rightPoint P H i
  let D := qmul w (qadd w qone)
  let a := naturalPoint h
  have e1 : Γ ⊢[PRAAx] naturalPoint one ≐ (qone : PTm n) := natural_point_one
  have d (m : PTm n) : Γ ⊢[PRAAx] kernelDenominator m P H i ≐ qmul (naturalPoint m) D := by
    change Γ ⊢[PRAAx] qmul (qmul (naturalPoint m) w) (qadd w (naturalPoint one)) ≐ _
    exact (qmul_congr (.eqRefl _) (qadd_congr (.eqRefl _) e1)).eqTrans (qmul_associative _ _ _)
  have db : Γ ⊢[PRAAx] lower D (num 6) one :=
    lower_congr ((d one).eqTrans ((qmul_congr e1 (.eqRefl D)).eqTrans
      ((qmul_commutative qone D).eqTrans (qmul_one_right D (qmul_canonical _ _)))))
      (Common.mul_one_right _) (.eqRefl _) (kernel_denominator_lower one P H i hP)
  have hsix : Γ ⊢[PRAAx] le one (num 6 : PTm n) := Common.one_le_succ (num 5)
  have ab := positive_product _ _ hsix hh
  have ib := reciprocal_identity_of_lower D (num 6) one hsix (le_refl one) db
  have ia := reciprocal_identity_of_lower a h one hh (le_refl one) (natural_point_lower h)
  have iab := reciprocal_identity_of_lower (qmul a D) (num 6*h) one ab (le_refl one)
    (lower_congr (d h) (.eqRefl _) (.eqRefl _) (kernel_denominator_lower h P H i hP))
  exact (product_reciprocal a D ia ib iab).eqTrans (by
    ipra_congr (reciprocal (var 0) : PTm 1) with [(d h).eqSymm])

/-- After multiplication by the original 1/h, each upward compiled
chart cell is the literal numerator cell at its original physical ordinate. -/
theorem perron_edge_cell_readback (C h J M S₀ H U A j : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hA : Γ ⊢[PRAAx] le one A) (hh : Γ ⊢[PRAAx] le one h)
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) :
    let Q := A*chartDenominator M S₀ left
    let P := A*S₀
    let i := monus (P*H) (A*U)+j
    Γ ⊢[PRAAx] qmul (reciprocal (naturalPoint h))
      (ap3 (rowF left false) j (perronEdgeVertex M S₀ A left) (closureData C M Q (A*U))) ≐
      rightNumeratorCell C h P H i := by
  let K := chartDilation M left
  let Q := A*chartDenominator M S₀ left
  let P := A*S₀
  let i := monus (P*H) (A*U)+j
  let x := perronEdgeNumerator M S₀ A left
  let p := point x Q j (A*U)
  let z := physicalArgument M p left
  let w := rightPoint P H i
  let G := poleDisplacementNumerator M S₀ U A x j left true
  let E := qmul w (qadd w qone)
  let a := reciprocal (naturalPoint h)
  let v := evaluate C w
  let d := contourStep P
  let u := reciprocal E
  have hk := chart_dilation_positive M left hM
  have hp := positive_product _ _ hA hS₀
  have hs := positive_product _ _ hS₀ hk
  have fact := chart_mesh_factorization (Γ := Γ) M S₀ A left
  have scale (g : PTm n) : Γ ⊢[PRAAx] qmul (naturalPoint K) (ofGaussian g Q) ≐ ofGaussian g P := by
    have den : Γ ⊢[PRAAx] ofGaussian g Q ≐ ofGaussian g (K*P) := by
      ipra_congr (ofGaussian (var 0) (var 1) : PTm 2) with [.eqRefl g,fact]
    exact (qmul_congr (.eqRefl _) den).eqTrans (cancel_chart_dilation g P K hp hk)
  have phys : Γ ⊢[PRAAx] z ≐ qmul (naturalPoint K)
      (qsub (centered J x Q j (A*U)) (chartPole J M S₀ U left true)) :=
    closure_physical_displacement J M S₀ U A x j left true hM hS₀ hk hA
  have query : Γ ⊢[PRAAx] qsub (centered J x Q j (A*U)) (chartPole J M S₀ U left true) ≐ ofGaussian G Q :=
    chart_query_displacement J M S₀ U A x j left true hs hA
  have originalPoint : Γ ⊢[PRAAx] ofGaussian G P ≐ w :=
    perron_edge_displacement M S₀ H U A j left true hM hS₀ hA hU
  have pointReadback := phys.eqTrans
    ((qmul_congr (.eqRefl (naturalPoint K)) query).eqTrans ((scale G).eqTrans originalPoint))
  have stepReadback : Γ ⊢[PRAAx] qmul (contourStep Q) (naturalPoint K) ≐ d :=
    (qmul_commutative _ _).eqTrans (scale (ComplexPhase.numerator one zero))
  have crust : Γ ⊢[PRAAx] qmul (evaluate C z) (reciprocal (qmul z (qadd z qone))) ≐ qmul v u := by
    have atE : Γ ⊢[PRAAx] qmul z (qadd z qone) ≐ E :=
      qmul_congr pointReadback (qadd_congr pointReadback (.eqRefl _))
    have inv : Γ ⊢[PRAAx] reciprocal (qmul z (qadd z qone)) ≐ u := by
      ipra_congr (reciprocal (var 0) : PTm 1) with [atE] using [u]
    exact qmul_congr (evaluate_congr (.eqRefl C) pointReadback) inv
  have chartCell : Γ ⊢[PRAAx] closureCell C M p (contourStep Q) left ≐ qmul d (qmul v u) :=
    (qmul_associative (contourStep Q) (naturalPoint K) _).eqSymm.eqTrans (qmul_congr stepReadback crust)
  have cell : Γ ⊢[PRAAx]
      ap3 (rowF left false) j (perronEdgeVertex M S₀ A left) (closureData C M Q (A*U)) ≐ qmul d (qmul v u) :=
    (congrAp3 _ (.eqRefl j) (edge_vertex_index M S₀ A left) (.eqRefl _)).eqTrans
      ((closure_row_at C M Q (A*U) j x left false).eqTrans chartCell)
  have grouped : Γ ⊢[PRAAx] qmul a (qmul d (qmul v u)) ≐ qmul (qmul d (qmul a u)) v :=
    (qmul_associative a d (qmul v u)).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) (qmul_commutative v u)).eqTrans
        ((qmul_shuffle a d u v).eqTrans ((qmul_associative (qmul a u) d v).eqSymm.eqTrans
          (qmul_congr (qmul_commutative (qmul a u) d) (.eqRefl v)))))
  exact (qmul_congr (.eqRefl a) cell).eqTrans (grouped.eqTrans
    (qmul_congr (qmul_congr (.eqRefl d) (kernel_reciprocal_scale h P H i hh hp)) (.eqRefl v)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureEdge
