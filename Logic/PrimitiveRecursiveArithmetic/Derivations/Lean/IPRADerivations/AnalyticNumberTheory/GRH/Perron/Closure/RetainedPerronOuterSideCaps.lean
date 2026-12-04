import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronUniformNumeratorBound
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronOuterSideArgument
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronOuterSideSum
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronRightNumeratorWindow

/-! The uniform polynomial estimate holds on the three actual outer
sides of either original Perron closure, for any positive refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSideCaps

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit bounded_radius_mono_den bounded_radius_mono_one)
open GaussianFactorBudget (power_positive)
open GaussianRationalHorner (qadd canonical)
open GaussianRationalMetric (bounded qsub qsub_canonical)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RetainedHorizontalContourGeometry (point rowCount subst_rowCount)
open RetainedKernelNumeratorPolynomial (mesh degreeCount)
open RetainedPerronNumeratorPolynomial (numeratorBuffer subst_numeratorBuffer)
open RetainedPerronRightNumeratorWindow (subst_mesh subst_degreeCount)
open RetainedPerronRegularChartBuffer (physicalArgument)
open RetainedPerronRationalWinding (chartDenominator chartLeft subst_chartDenominator subst_chartLeft)
open RetainedPerronClosureClearance (refined_chart_bounds)
open RetainedPerronOuterSideGeometry (farVertex)
open RetainedPerronOuterSideArgument (shiftedArgument shifted_argument_bounds)
open RetainedPerronOuterSideCells (sideNumerator)
open RetainedPerronOuterSideSum (horizontalNumeratorCapWithDenominator verticalNumeratorCapWithDenominator
  horizontalNumeratorCap verticalNumeratorCap)
open RetainedPerronUniformNumeratorBound (numerator_bound_at)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The precision disk radius for both physical z and z−2 on the
selected rational closure. -/
def outerSideRadius (M H : PTm n) : PTm n := M+H+num 6

ipra_subst outerSideRadius [PTm.subst_num]

private theorem grid_numerator_cap (p B N G J M H S₀ U A x j D : PTm n) (left : Bool)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) (hj : Γ ⊢[PRAAx] le j (two*(A*U)))
    (hl : Γ ⊢[PRAAx] le (A*chartLeft M S₀) x)
    (hr : Γ ⊢[PRAAx] le x (two*(A*chartDenominator M S₀ left)))
    (order : Γ ⊢[PRAAx] if left then le N B else le B N)
    (hD : Γ ⊢[PRAAx] le one D) (hDN : Γ ⊢[PRAAx] le D (pw N two))
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*outerSideRadius M H)+num 46) (unit p)) :
    let V := outerSideRadius M H
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    Γ ⊢[PRAAx] bounded (sideNumerator C M S₀ U A x j left) (two*pw B (num 3)) D := by
  let V := outerSideRadius M H
  let R := M+H+num 4
  let z := physicalArgument M (point x (A*chartDenominator M S₀ left) j (A*U)) left
  let w := shiftedArgument M S₀ U A x j left
  have cz : Γ ⊢[PRAAx] canonical z := qsub_canonical _ _
  have grid := shifted_argument_bounds J M H S₀ U A x j left hM hS₀ hA hU hj hl hr
  have hw : Γ ⊢[PRAAx] bounded w R one := grid.andE₂.andE₂.andE₁
  have rV : Γ ⊢[PRAAx] R+two ≐ V := by dsimp only [R,V,outerSideRadius]; ipra_ring
  have sum : Γ ⊢[PRAAx] bounded (qadd (naturalPoint two) w) (two+R) one :=
    bounded_sum_same (naturalPoint two) w two R one (le_refl one) (natural_point_bound two) hw
  have hz : Γ ⊢[PRAAx] bounded z V one :=
    bound_congr (add_sub_right (naturalPoint two) z cz) ((add_comm two R).eqTrans rV) (.eqRefl _) sum
  have hw' : Γ ⊢[PRAAx] bounded w V one :=
    bounded_radius_mono_one (le_congr (.eqRefl _) rV (le_add_right R two)) hw
  have sign : Γ ⊢[PRAAx] if left then rationalLE (fstT w) (natCode zero)
      else rationalLE (natCode zero) (fstT w) := by
    cases left <;> exact grid.andE₂.andE₂.andE₂.andE₂.andE₁
  exact bounded_radius_mono_den hD hDN
    (numerator_bound_at p B N G V z left hB hN hBG hNG hz hw' order sign pay)

/-- The same pointwise bound in a row formula's shifted context. -/
private theorem shifted_grid_numerator_cap (p B N G J M H S₀ U A D : PTm n) (left : Bool)
    (P : Fm PTm (n+1)) (x j : PTm (n+1))
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hU : Γ ⊢[PRAAx] le U (S₀*H))
    (hj : (P :: Γ.map Fm.shift) ⊢[PRAAx] le j (two*(Syn.shift A*Syn.shift U)))
    (hl : (P :: Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift A*chartLeft (Syn.shift M) (Syn.shift S₀)) x)
    (hr : (P :: Γ.map Fm.shift) ⊢[PRAAx] le x (two*(Syn.shift A*chartDenominator (Syn.shift M) (Syn.shift S₀) left)))
    (order : Γ ⊢[PRAAx] if left then le N B else le B N)
    (hD : Γ ⊢[PRAAx] le one D) (hDN : Γ ⊢[PRAAx] le D (pw N two))
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*outerSideRadius M H)+num 46) (unit p)) :
    let V := outerSideRadius M H
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    (P :: Γ.map Fm.shift) ⊢[PRAAx] bounded (sideNumerator (Syn.shift C) (Syn.shift M) (Syn.shift S₀)
      (Syn.shift U) (Syn.shift A) x j left) (Syn.shift (two*pw B (num 3))) (Syn.shift D) := by
  let Δ := P :: Γ.map Fm.shift
  let s (q : PTm n) := Syn.shift q
  have ord : Δ ⊢[PRAAx] if left then le (s N) (s B) else le (s B) (s N) := by
    cases left <;> exact (Order.shift_le order).wk
  have exactCap := grid_numerator_cap (Γ := Δ) (s p) (s B) (s N) (s G) (s J) (s M) (s H) (s S₀)
    (s U) (s A) x j (s D) left
    (Order.shift_one_le hB).wk
    (Order.shift_one_le hN).wk
    (by simpa only [s,Syn.shift,subst_unit] using (Order.shift_le hBG).wk (ψ := P))
    (by simpa only [s,Syn.shift,subst_unit] using (Order.shift_le hNG).wk (ψ := P))
    (by simpa only [s,Syn.shift,PTm.subst_succ,PTm.subst_zero] using (Order.shift_le hM).wk (ψ := P))
    (Order.shift_one_le hS₀).wk
    (Order.shift_one_le hA).wk
    (by simpa only [s,Syn.shift,PTm.subst_mul] using (Order.shift_le hU).wk (ψ := P))
    hj hl hr ord (Order.shift_one_le hD).wk
    (by simpa only [s,Syn.shift,pw,subst_ap2,PTm.subst_succ,PTm.subst_zero] using
      (Order.shift_le hDN).wk (ψ := P))
    (by simpa only [s,Syn.shift,PTm.subst_add,PTm.subst_mul,PTm.subst_num,pw,subst_ap2,subst_outerSideRadius,
      subst_unit] using (Order.shift_le pay).wk (ψ := P))
  simpa only [s,Δ,Syn.shift,subst_numeratorBuffer,subst_mesh,subst_degreeCount,subst_outerSideRadius,
    PTm.subst_add,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero,pw,subst_ap2] using exactCap

private theorem far_vertex_in_range (M S₀ A : PTm n) (left : Bool)
    (h : Γ ⊢[PRAAx] le (A*chartLeft M S₀) (two*(A*chartDenominator M S₀ left))) :
    Γ ⊢[PRAAx] le (A*chartLeft M S₀) (farVertex M S₀ A left) ⋏
      le (farVertex M S₀ A left) (two*(A*chartDenominator M S₀ left)) := by
  cases left
  · exact .andI (le_add_right _ _) (le_congr (eq_add_of_le h) (.eqRefl _) (le_refl _))
  · exact .andI (le_refl _) h

private theorem closure_numerator_caps_at_denominator (p B N G J M H S₀ U A D : PTm n) (left : Bool)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hU : Γ ⊢[PRAAx] le U (S₀*H))
    (order : Γ ⊢[PRAAx] if left then le N B else le B N)
    (hD : Γ ⊢[PRAAx] le one D) (hDN : Γ ⊢[PRAAx] le D (pw N two))
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*outerSideRadius M H)+num 46) (unit p)) :
    let V := outerSideRadius M H
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let K := two*pw B (num 3)
    Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U A K D left false ⋏
      horizontalNumeratorCapWithDenominator C M S₀ U A K D left true ⋏
      verticalNumeratorCapWithDenominator C M S₀ U A K D left := by
  let V := outerSideRadius M H
  let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
  let K := two*pw B (num 3)
  let S := A*chartDenominator M S₀ left
  let L := A*chartLeft M S₀
  let Q := A*U
  let W := rowCount S L
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  have sL : s L = s A*chartLeft (s M) (s S₀) := by
    simp only [s,L,Syn.shift,PTm.subst_mul,subst_chartLeft]
  have sS : s S = s A*chartDenominator (s M) (s S₀) left := by
    simp only [s,S,Syn.shift,PTm.subst_mul,subst_chartDenominator]
  have sW : s W = rowCount (s S) (s L) := subst_rowCount _ _ _
  have sQ : s Q = s A*s U := by simp only [s,Q,Syn.shift,PTm.subst_mul]
  have s2Q : s (two*Q) = two*(s A*s U) := by
    rw [show s (two*Q) = two*(s Q) by simp only [s,Syn.shift,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero],sQ]
  have width := (refined_chart_bounds M S₀ U A H left hM hS₀ hA hU).andE₂.andE₁
  have far := far_vertex_in_range M S₀ A left width
  have shiftedWidth (P : Fm PTm (n+1)) : (P :: Γ.map Fm.shift) ⊢[PRAAx] le (s L) (two*(s S)) := by
    rw [sL, sS]
    simpa only [s,Syn.shift,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,subst_chartLeft,
      subst_chartDenominator] using (Order.shift_le width).wk (ψ := P)
  have horiz (top : Bool) : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U A K D left top := by
    let j := if top then zero+two*Q else zero
    refine .allI (.impI ?_)
    let P := lt i (s W)
    let Δ := P :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (rowCount (s S) (s L)) := by
      have h0 : Δ ⊢[PRAAx] lt i (s W) := Prf.hyp0
      simpa only [sW] using h0
    have hspan : Δ ⊢[PRAAx] le (s L+i) (two*(s S)) :=
      le_congr (.eqRefl _) (eq_add_of_le (shiftedWidth P)).eqSymm
        (add_le_add_left (s L) (le_of_lt hi))
    have hlo : Δ ⊢[PRAAx] le (s A*chartLeft (s M) (s S₀)) (s L+i) := by
      rw [← sL]
      exact le_add_right _ _
    have hhi : Δ ⊢[PRAAx] le (s L+i) (two*(s A*chartDenominator (s M) (s S₀) left)) := by
      rw [← sS]
      exact hspan
    have ordinate : Δ ⊢[PRAAx] le (s j) (two*(s A*s U)) := by
      cases top
      · have zeroShift : s j = zero := by simp only [s,j,Syn.shift,Bool.false_eq_true,if_false,PTm.subst_zero]
        rw [zeroShift]
        exact zero_le _
      · have topShift : s j = zero+two*(s A*s U) := by
          change s (zero+two*Q) = _
          rw [show s (zero+two*Q) = zero+s (two*Q) by simp only [s,Syn.shift,PTm.subst_add,PTm.subst_zero],s2Q]
        rw [topShift]
        exact le_congr (zero_add _).eqSymm (.eqRefl _) (le_refl _)
    exact shifted_grid_numerator_cap p B N G J M H S₀ U A D left P (s L+i) (s j)
      hB hN hBG hNG hM hS₀ hA hU ordinate hlo hhi order hD hDN pay
  have vert : Γ ⊢[PRAAx] verticalNumeratorCapWithDenominator C M S₀ U A K D left := by
    let X := farVertex M S₀ A left
    refine .allI (.impI ?_)
    let P := lt i (s (two*Q))
    let Δ := P :: Γ.map Fm.shift
    have h0 : Δ ⊢[PRAAx] lt i (s (two*Q)) := Prf.hyp0
    have ordinate : Δ ⊢[PRAAx] le i (two*(s A*s U)) := by
      rw [← s2Q]
      exact le_of_lt h0
    have hlo : Δ ⊢[PRAAx] le (s A*chartLeft (s M) (s S₀)) (s X) := by
      rw [← sL]
      exact (Order.shift_le far.andE₁).wk
    have hhi : Δ ⊢[PRAAx] le (s X) (two*(s A*chartDenominator (s M) (s S₀) left)) := by
      have rwS : s (two*S) = two*(s S) := by simp only [s,Syn.shift,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]
      rw [← sS, ← rwS]
      exact (Order.shift_le far.andE₂).wk
    exact shifted_grid_numerator_cap p B N G J M H S₀ U A D left P (s X) i
      hB hN hBG hNG hM hS₀ hA hU ordinate hlo hhi order hD hDN pay
  exact .andI (horiz false) (.andI (horiz true) vert)

/-- All three original outer sides retain the numerator bound 2B³/N²
at the same paid precision and arbitrary positive refinement. -/
theorem closure_numerator_caps_with_denominator (p B N G J M H S₀ U A : PTm n) (left : Bool)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hU : Γ ⊢[PRAAx] le U (S₀*H))
    (order : Γ ⊢[PRAAx] if left then le N B else le B N)
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*outerSideRadius M H)+num 46) (unit p)) :
    let V := outerSideRadius M H
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let K := two*pw B (num 3)
    let P := pw N two
    Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U A K P left false ⋏
      horizontalNumeratorCapWithDenominator C M S₀ U A K P left true ⋏
      verticalNumeratorCapWithDenominator C M S₀ U A K P left :=
  closure_numerator_caps_at_denominator p B N G J M H S₀ U A (pw N two) left
    hB hN hBG hNG hM hS₀ hA hU order (power_positive N two hN) (le_refl _) pay

/-- Every original outer side gets the same numerator cap at the
same paid precision, independently of the size of its refinement. -/
theorem closure_numerator_caps (p B N G J M H S₀ U A : PTm n) (left : Bool)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hU : Γ ⊢[PRAAx] le U (S₀*H))
    (order : Γ ⊢[PRAAx] if left then le N B else le B N)
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*outerSideRadius M H)+num 46) (unit p)) :
    let V := outerSideRadius M H
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let K := two*pw B (num 3)
    Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ U A K left false ⋏
      horizontalNumeratorCap C M S₀ U A K left true ⋏ verticalNumeratorCap C M S₀ U A K left :=
  closure_numerator_caps_at_denominator p B N G J M H S₀ U A one left
    hB hN hBG hNG hM hS₀ hA hU order (le_refl one) (power_positive N two hN) pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSideCaps
