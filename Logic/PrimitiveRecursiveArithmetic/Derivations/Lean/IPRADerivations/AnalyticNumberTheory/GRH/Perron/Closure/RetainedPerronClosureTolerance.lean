import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureFold
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronWindingSchedule

/-! Quantitative finite Perron closure on the prescribed rational mesh,
with the regular polynomial and the two winding contributions sharing
the very same computed refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureTolerance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qzero qadd qmul evaluate qmul_canonical positive_product)
open GaussianRationalMetric (qsub qnegative distanceBounded)
open GaussianRationalSyntheticDivision (qone qzero_add qzero_canonical)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalLowerBounds (lower)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianNameArithmetic (sum_distance)
open RetainedPerronRationalWinding (chartDilation chartDenominator chartLeft chartPole chartRefinement)
open RetainedPerronWindingGeometry (closingScale)
open RetainedPerronTwoPoleWinding (commonPoleMesh poleRectangle)
open RetainedPerronRegularChartBuffer (chartRegularBuffer chart_regular_length chart_regular_canonical)
open RetainedPerronClosureFold (rowClearance closureFold closure_fold_split subst_chart_pole)
open RetainedPerronClosureClearance (chart_dilation_positive refined_chart_bounds horizontal_pole_clearance
  vertical_pole_clearance)
open RetainedPerronWindingSchedule (rationalRefinementFloor rational_left_winding_paid
  rational_right_winding_paid turnClock)
open RetainedHorizontalContourGeometry (centered rowCount subst_rowCount)
open CharacterMachinFullTurnName (fullTurnName)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem actual_row_clearance (J M S₀ U A m : PTm n) (left horizontal high : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hU : Γ ⊢[PRAAx] le one U) (hA : Γ ⊢[PRAAx] le one A) :
    let S := A*chartDenominator M S₀ left
    let L := A*chartLeft M S₀
    let H := A*U
    let a := if horizontal then L else zero
    let b := if horizontal then (if high then zero+two*H else zero) else (if high then L+rowCount S L else L)
    Γ ⊢[PRAAx] rowClearance J S H (chartPole J M S₀ U left true) (chartPole J M S₀ U left false)
      S a b m horizontal := by
  let S := A*chartDenominator M S₀ left
  let L := A*chartLeft M S₀
  let H := A*U
  let a := if horizontal then L else zero
  let b := if horizontal then (if high then zero+two*H else zero) else (if high then L+rowCount S L else L)
  refine .allI (.impI ?_)
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (s m) :: Γ.map Fm.shift
  let x := if horizontal then s a+i else s b
  let j := if horizontal then s b else s a+i
  have shift (u v : PTm n) (h : Γ ⊢[PRAAx] le u v) : Δ ⊢[PRAAx] le (s u) (s v) := by
    simpa only [s,Fm.shift,Syn.shift,subst_le] using h.shift.wk
  have shS : s S = s A*chartDenominator (s M) (s S₀) left := by
    cases left <;> simp only [s,S,Syn.shift,chartDenominator,chartDilation,closingScale,Bool.false_eq_true,
      if_false,if_true,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero]
  have shL : s L = s A*chartLeft (s M) (s S₀) := by
    simp only [s,L,Syn.shift,chartLeft,closingScale,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero]
  have shH : s H = s A*s U := by simp only [s,H,Syn.shift,PTm.subst_mul]
  have each (atZero : Bool) : Δ ⊢[PRAAx] lower
      (qsub (centered (s J) x (s S) j (s H)) (s (chartPole J M S₀ U left atZero))) one (s S) := by
    have shP := subst_chart_pole (fun v : Fin n => var v.succ) J M S₀ U left atZero
    have hm : Δ ⊢[PRAAx] le two (s M) := by
      simpa only [s,Syn.shift,PTm.subst_succ,PTm.subst_zero] using shift _ _ hM
    have hs : Δ ⊢[PRAAx] le one (s S₀) := by
      simpa only [s,Syn.shift,PTm.subst_succ,PTm.subst_zero] using shift _ _ hS₀
    have hu : Δ ⊢[PRAAx] le one (s U) := by
      simpa only [s,Syn.shift,PTm.subst_succ,PTm.subst_zero] using shift _ _ hU
    have ha : Δ ⊢[PRAAx] le one (s A) := by
      simpa only [s,Syn.shift,PTm.subst_succ,PTm.subst_zero] using shift _ _ hA
    have hp : s (chartPole J M S₀ U left atZero) = chartPole (s J) (s M) (s S₀) (s U) left atZero :=
      shP
    cases horizontal
    · have wall : s b = (if high then s L+rowCount (s S) (s L) else s L) := by
        cases high <;> simp only [s,b,Bool.false_eq_true,if_false,if_true,Syn.shift,PTm.subst_add,subst_rowCount]
      have v := vertical_pole_clearance (Γ := Δ) (s J) (s M) (s S₀) (s U) (s A) (s a+i) left high atZero hm hs ha
      simpa only [x,j,Bool.false_eq_true,if_false,shS,shL,shH,hp,wall] using v
    · have wall : s b = (if high then zero+two*(s A*s U) else zero) := by
        cases high <;> simp only [s,b,H,if_true,if_false,Bool.false_eq_true,Syn.shift,PTm.subst_add,
          PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]
      have v := horizontal_pole_clearance (Γ := Δ) (s J) (s M) (s S₀) (s U) (s A) (s a+i) left high atZero hm hs hu ha
      simpa only [x,j,if_true,shS,shH,hp,wall] using v
  exact .andI (each true) (each false)

/-- Finite closure identity with the pole distances paid by the actual
positive height and original affine chart. -/
theorem closure_fold_split_at_selected_height (C d J M S₀ U A : PTm n) (left : Bool)
    (hd : Γ ⊢[PRAAx] le one d) (hC : Γ ⊢[PRAAx] length C ≐ succ (succ d))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hU : Γ ⊢[PRAAx] le one U) (hA : Γ ⊢[PRAAx] le one A) :
    let S := A*chartDenominator M S₀ left
    let L := A*chartLeft M S₀
    let H := A*U
    Γ ⊢[PRAAx] closureFold C M S₀ U A left ≐
      qadd (RetainedPolynomialContourFold.fold (chartRegularBuffer C d M left) S L H)
        (qadd (poleRectangle J S L H (chartPole J M S₀ U left true) (evaluate C qzero))
          (poleRectangle J S L H (chartPole J M S₀ U left false) (qnegative (evaluate C (qnegative qone))))) := by
  let S := A*chartDenominator M S₀ left
  let L := A*chartLeft M S₀
  let H := A*U
  let W := rowCount S L
  exact closure_fold_split C d J M S₀ U A S left hd hC hM hS₀ hA
    (positive_product _ _ hA (positive_product _ _ hS₀ (chart_dilation_positive M left hM)))
    (.andI (actual_row_clearance J M S₀ U A W left true false hM hS₀ hU hA)
      (.andI (actual_row_clearance J M S₀ U A W left true true hM hS₀ hU hA)
        (.andI (actual_row_clearance J M S₀ U A (two*H) left false true hM hS₀ hU hA)
          (actual_row_clearance J M S₀ U A (two*H) left false false hM hS₀ hU hA))))

/-- One explicit clock pays both the prescribed winding refinement and
the regular polynomial quadrature. -/
def closureRefinementFloor (C d J M S₀ U H T : PTm n) (left : Bool) : PTm n :=
  rationalRefinementFloor C J M S₀ U H T left+
    RetainedPolynomialContourFold.meshFloor (chartRegularBuffer C d M left) (pred d) H T

private theorem closure_payment (C d J M S₀ U H F T : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hF : Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ U H T left) F) :
    let A := chartRefinement J M S₀ U F left
    Γ ⊢[PRAAx] le one A ⋏ le (rationalRefinementFloor C J M S₀ U H T left) F ⋏
      le (RetainedPolynomialContourFold.meshFloor (chartRegularBuffer C d M left) (pred d) H T)
        (A*chartDenominator M S₀ left) := by
  let K := rationalRefinementFloor C J M S₀ U H T left
  let P := RetainedPolynomialContourFold.meshFloor (chartRegularBuffer C d M left) (pred d) H T
  let A := chartRefinement J M S₀ U F left
  let r := chartPole J M S₀ U left true
  let s := chartPole J M S₀ U left false
  have kf := le_trans (le_add_right (Γ := Γ) K P) hF
  have pf := le_trans (le_add_left (Γ := Γ) P K) hF
  have fa : Γ ⊢[PRAAx] le one F := le_trans (Common.one_le_succ _) kf
  have den := positive_product (Γ := Γ) _ _ (raw_den_positive r) (raw_den_positive s)
  have da := positive_product (Γ := Γ) _ _ hS₀ (chart_dilation_positive M left hM)
  have fA : Γ ⊢[PRAAx] le F A := le_congr (Common.mul_one_right F) (.eqRefl _) (mul_le_mul_left F den)
  have mesh : Γ ⊢[PRAAx] le A (A*chartDenominator M S₀ left) :=
    le_congr (Common.mul_one_right A) (.eqRefl _) (mul_le_mul_left A da)
  exact .andI (le_trans fa fA) (.andI kf (le_trans pf (le_trans fA mesh)))

private theorem closure_regular_tolerance (C d J M S₀ U H F T : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) (hT : Γ ⊢[PRAAx] le one T)
    (hF : Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ U H T left) F) :
    let A := chartRefinement J M S₀ U F left
    Γ ⊢[PRAAx] distanceBounded
      (RetainedPolynomialContourFold.fold (chartRegularBuffer C d M left)
        (A*chartDenominator M S₀ left) (A*chartLeft M S₀) (A*U)) qzero one T := by
  let A := chartRefinement J M S₀ U F left
  have pay := closure_payment C d J M S₀ U H F T left hM hS₀ hF
  have grid := refined_chart_bounds M S₀ U A H left hM hS₀ pay.andE₁ hU
  exact RetainedPolynomialContourFold.signed_tolerance _ (pred d) _ _ _ H T
    (chart_regular_length C d M left) (chart_regular_canonical C d M left)
    grid.andE₁ grid.andE₂.andE₁ grid.andE₂.andE₂.andE₁ grid.andE₂.andE₂.andE₂ hT pay.andE₂.andE₂

/-- The original left closure gives the sum of the two actual residues
times the full turn, to 11/T on the common finite grid. -/
theorem left_closure_tolerance (C d J M S₀ U H F t z T : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hC : Γ ⊢[PRAAx] length C ≐ succ (succ d))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hUp : Γ ⊢[PRAAx] le one U)
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) (hT : Γ ⊢[PRAAx] le one T)
    (hF : Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ U H T true) F)
    (ht : Γ ⊢[PRAAx] le (turnClock C T) t) :
    let A := chartRefinement J M S₀ U F true
    let residues := qsub (evaluate C qzero) (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded (closureFold C M S₀ U A true)
      (qmul residues (ap2 fullTurnName t z)) (num 11) T := by
  let A := chartRefinement J M S₀ U F true
  have pay := closure_payment C d J M S₀ U H F T true hM hS₀ hF
  have split := closure_fold_split_at_selected_height C d J M S₀ U A true hd hC hM hS₀ hUp pay.andE₁
  have reg := closure_regular_tolerance C d J M S₀ U H F T true hM hS₀ hU hT hF
  have poles := rational_left_winding_paid C J M S₀ U H F t z T hM hS₀ hUp hU hT pay.andE₂.andE₁ ht
  exact distance_congr split.eqSymm (qzero_add _ (qmul_canonical _ _)) (by ipra_ring) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ hT reg poles)

/-- Both poles are exterior to the original right closure, whose
entire finite rational sum is therefore within 3/T of zero. -/
theorem right_closure_tolerance (C d J M S₀ U H F T : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hC : Γ ⊢[PRAAx] length C ≐ succ (succ d))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hUp : Γ ⊢[PRAAx] le one U)
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) (hT : Γ ⊢[PRAAx] le one T)
    (hF : Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ U H T false) F) :
    let A := chartRefinement J M S₀ U F false
    Γ ⊢[PRAAx] distanceBounded (closureFold C M S₀ U A false) qzero (num 3) T := by
  let A := chartRefinement J M S₀ U F false
  have pay := closure_payment C d J M S₀ U H F T false hM hS₀ hF
  have split := closure_fold_split_at_selected_height C d J M S₀ U A false hd hC hM hS₀ hUp pay.andE₁
  have reg := closure_regular_tolerance C d J M S₀ U H F T false hM hS₀ hU hT hF
  have poles := rational_right_winding_paid C J M S₀ U H F T hM hS₀ hU hT pay.andE₂.andE₁
  exact distance_congr split.eqSymm (qzero_add _ qzero_canonical) (by ipra_ring) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ hT reg poles)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureTolerance
